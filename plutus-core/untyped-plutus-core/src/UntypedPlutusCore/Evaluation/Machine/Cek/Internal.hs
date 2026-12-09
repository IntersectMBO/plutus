-- editorconfig-checker-disable-file
{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE ConstraintKinds #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DeriveAnyClass #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE ImplicitParams #-}
{-# LANGUAGE InstanceSigs #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE NPlusKPatterns #-}
{-# LANGUAGE NamedFieldPuns #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE UndecidableSuperClasses #-}
{-# LANGUAGE ViewPatterns #-}
-- See Note [CEK common-block elimination].
{-# OPTIONS_GHC -O2 -fno-cmm-elim-common-blocks -fno-warn-orphans -fspec-constr-count=9 #-}

-- | The CEK machine.
module UntypedPlutusCore.Evaluation.Machine.Cek.Internal
-- See Note [Compilation peculiarities].
  ( EvaluationResult (..)
  , CekResult (..)
  , cekResultToEither
  , mapTermCekResult
  , CekReport (..)
  , CekValue (..)
  , DischargeResult (..)
  , dischargeResultToTerm
  , ArgStack (..)
  , EmptyOrMultiStack (..)
  , ArgStackNonEmpty (..)
  , CekUserError (..)
  , CekEvaluationException
  , CekBudgetSpender (..)
  , ExBudgetInfo (..)
  , InitBudgeting (..)
  , CekEmitter
  , CekEmitterInfo (..)
  , EmitterMode (..)
  , CekM (..)
  , ErrorWithCause (..)
  , EvaluationError (..)
  , ExBudgetCategory (..)
  , StepKind (..)
  , ThrowableBuiltins
  , splitStructuralOperational
  , unsafeSplitStructuralOperational
  , RunCek (runCekDeBruijn)
  , MachineRunner
  , runCekDeBruijnInline
  , dischargeCekValue
  , throwErrorWithValue
  , Context (..)
  , CekValEnv
  , GivenCekReqs
  , GivenCekSpender
  , StepCounter
  , NumberOfStepCounters
  , CounterSize
  , TotalCountIndex
  , Slippage
  , defaultSlippage
  , NTerm
  , runCekM
  )
where

import PlutusPrelude

import UntypedPlutusCore.Core

import Data.RandomAccessList.Class qualified as Env
import Data.RandomAccessList.SkewBinary qualified as Env
import PlutusCore.Builtin
import PlutusCore.DeBruijn
import PlutusCore.Evaluation.Machine.ExBudget
import PlutusCore.Evaluation.Machine.ExBudgetStream
import PlutusCore.Evaluation.Machine.ExMemoryUsage
import PlutusCore.Evaluation.Machine.Exception
import PlutusCore.Evaluation.Machine.MachineParameters
import PlutusCore.Evaluation.Result
import PlutusCore.Pretty

import UntypedPlutusCore.Evaluation.Machine.Cek.CekMachineCosts
  ( CekMachineCosts
  , CekMachineCostsBase (..)
  )
import UntypedPlutusCore.Evaluation.Machine.Cek.StepCounter

import Control.Exception qualified as Exception
import Control.Monad (unless, when)
import Control.Monad.Catch
import Control.Monad.Except (MonadError, catchError, throwError, tryError)
import Control.Monad.Primitive (PrimMonad (..))
import Control.Monad.ST
import Control.Monad.ST.Unsafe
import Data.Bifunctor
import Data.DList qualified as DList
import Data.Functor.Identity
import Data.Hashable (Hashable)
import Data.Kind qualified as GHC
import Data.Primitive.Array (Array (..))
import Data.Proxy
import Data.Semigroup (stimes)
import Data.Text (Text)
import GHC.Exts qualified as GHC (noinline)
import GHC.Generics
import GHC.TypeLits
import Prettyprinter
import Universe

{- Note [Compilation peculiarities]
READ THIS BEFORE TOUCHING ANYTHING IN THIS FILE

Don't use @StrictData@, it makes the machine slower by several percent.

Exporting the 'computeCek' function from this module causes the CEK machine to become slower by
up to 25%. I repeat: just adding 'computeCek' to the export list makes the evaluator substantially
slower. The reason for this is that with 'computeCek' exported the generated GHC Core is much worse:
it contains more lambdas, allocates more stuff etc. While perhaps surprising, this is not an
unusual behavior of the compiler as https://wiki.haskell.org/Performance/GHC explains:

> Indeed, generally speaking GHC will inline across modules just as much as it does within modules,
> with a single large exception. If GHC sees that a function 'f' is called just once, it inlines it
> regardless of how big 'f' is. But once 'f' is exported, GHC can never see that it's called exactly
> once, even if that later turns out to be the case. This inline-once optimisation is pretty
> important in practice.
>
> So: if you care about performance, do not export functions that are not used outside the module
> (i.e. use an explicit export list, and keep it as small as possible).

The transition functions inline before GHC turns the recursive workers into join points.
Their continuations preserve known value constructors across those recursive boundaries.
See Note [CEK transition continuations]. For the recursive workers themselves:

1. GHC is _usually_ smart enough to perform the worker/wrapper transformation and inline the wrapper
   (however experiments have shown that sticking the internals of the CEK machine, budgeting modes
   and the API into the same file prevents GHC from performing the worker/wrapper transformation for
   some reason likely related to "we've been compiling this for too long, let's leave it at that"
2. GHC can tailor local workers such as 'computeCekRec' to their particular invocation in
   'runCekDeBruijnInline', using knowledge of their callers to optimize the machine.

The recursive workers are local to 'enterComputeCek'. We inline the enclosing functions so
that GHC sees the entire loop when compiling 'runCekDeBruijnInline' at @RestrictingSt@ and
@DefaultUni@.

Another problem is handling mutual recursion between the computing, returning and application
workers. If we keep these functions at the top level, GHC cannot pull the constraints out
of the family (confirmed by inspecting Core: GHC thinks that since the superclass constraints
populating the dictionary representing the @Ix fun@ constraint are redundant, they can be replaced
with calls to 'error' in a recursive call, but that changes the dictionary and so it can no longer
be pulled out of recursion). But that entails passing a redundant argument around, which slows down
the machine a tiny little bit.

Hence we define all happy-path functions having CEK-machine-specific constraints as local
functions making use of a shared context from their parent function. This also allows GHC to inline
almost all of the machine into a single definition (with a bunch of recursive join points in it).

In general, it's advised to run benchmarks (and look at Core output if the results are suspicious)
on any changes in this file.

Finally, it's important to put bang patterns on any 'Int' arguments to ensure that GHC unboxes them:
this can make a surprisingly large difference.
-}

{- Note [CEK common-block elimination]
Cmm common-block elimination shares identical blocks by redirecting their incoming edges
to a single copy. It normally reduces code size and is enabled by both -O1 and -O2.
We disable it in this module because it can turn a register-only CEK transition into
a sequence of stack stores and reloads, even when the transition makes no function call.

The interaction is between context specialization, conditional budget spending and GHC's
stack layout. For example, computing an 'Apply' increments the step counter, conditionally
calls 'spendAccumulatedBudget', and continues with 'FrameAwaitFunTerm env arg ctx'.
Specialization eliminates this frame allocation and passes its fields directly to a
computing worker. Before common-block elimination, the two continuations look like:

    fast:         set worker arguments; jump to specialized compute
    budgetReturn: set worker arguments; jump to specialized compute

Only budgetReturn is the return continuation of the budget call. The fast path already
has its arguments in registers. However, the blocks contain identical assignments and
jumps, so common-block elimination merges them. The merged block is now both an ordinary
branch target and a call-return continuation.

GHC lays out the stack after this merge. A call-return continuation must recover its live
values from the stack, so the stack pass also makes the direct incoming branch save the
values that the continuation expects. Thus the fast path pays for preserving state across
a call that it did not make. These accesses survive into native code. In a GHC 9.6.7
x86-64 build, the generic Apply fast path acquired four pointer stores and nine pointer
loads on the GHC stack: four dynamic values were saved, and those values plus five captured
machine inputs were reloaded. This is separate from the native register allocator's spills.

Without context specialization, allocating FrameAwaitFunTerm kept these paths distinct:
the fast path used heap space already reserved, while the budget-return path reserved
space anew. Eliminating the allocation made the continuations identical and exposed this
interaction. Keeping the allocation would sacrifice the benefit of specialization.

Disabling common-block elimination preserves the separate continuations and lets the
fast path retain its values in registers. The override follows -O2 because -O2 enables
the pass. This retains Core specialization and the other Cmm optimizations. It also
forgoes useful block sharing elsewhere in the module and can change native register
allocation, so fewer GHC-stack accesses alone do not establish a timing improvement.
The separate fast continuation and its lack of stack saves/reloads are properties of the
generated Cmm and assembly to check when changing GHC or the transition workers.
-}

{-| The 'Term's that CEK can execute must have DeBruijn binders
'Name' is not necessary but we leave it here for simplicity and debuggability. -}
type NTerm uni fun = Term NamedDeBruijn uni fun

-- | The result of evaluating a term with the CEK machine.
data CekResult name uni fun
  = CekFailure (CekEvaluationException name uni fun)
  | CekSuccessConstant (Some (ValueOf uni))
  | CekSuccessNonConstant (Term name uni fun ())

-- | All info produced by a CEK machine run.
data CekReport cost name uni fun = CekReport
  { _cekReportResult :: CekResult name uni fun
  -- ^ The result of evaluation.
  , _cekReportCost :: cost
  -- ^ The final @cost@ value.
  , _cekReportLogs :: [Text]
  -- ^ Logs emitted during evaluation.
  }

{-| Convert the given 'CekResult' into an 'Either'.
This is useful, because in the ledger API we care whether the result is a constant or not, but in
tests, executables etc we don't and so handling an either-error-or-term is more natural. -}
cekResultToEither
  :: CekResult name uni fun
  -> Either (CekEvaluationException name uni fun) (Term name uni fun ())
cekResultToEither (CekFailure err) = Left err
cekResultToEither (CekSuccessConstant val) = Right $ Constant () val
cekResultToEither (CekSuccessNonConstant term) = Right term

-- | Apply the given function to the 'Term' (if any) stored in the given 'CekResult'.
mapTermCekResult
  :: (Term name uni fun () -> Term name' uni fun ())
  -> CekResult name uni fun
  -> CekResult name' uni fun
mapTermCekResult f (CekFailure err) = CekFailure $ f <$> err
mapTermCekResult _ (CekSuccessConstant val) = CekSuccessConstant val
mapTermCekResult f (CekSuccessNonConstant term) = CekSuccessNonConstant $ f term

data StepKind
  = BConst
  | BVar
  | BLamAbs
  | BApply
  | BDelay
  | BForce
  | BBuiltin -- Cost of evaluating a Builtin AST node, not the function itself
  | BConstr
  | BCase
  deriving stock (Show, Eq, Ord, Generic, Enum, Bounded)
  deriving anyclass (NFData, Hashable)

cekStepCost :: CekMachineCosts -> StepKind -> ExBudget
cekStepCost costs =
  runIdentity . \case
    BConst -> cekConstCost costs
    BVar -> cekVarCost costs
    BLamAbs -> cekLamCost costs
    BApply -> cekApplyCost costs
    BDelay -> cekDelayCost costs
    BForce -> cekForceCost costs
    BBuiltin -> cekBuiltinCost costs
    BConstr -> cekConstrCost costs
    BCase -> cekCaseCost costs

data ExBudgetCategory fun
  = BStep StepKind
  | BBuiltinApp fun -- Cost of evaluating a fully applied builtin function
  | BStartup
  deriving stock (Show, Eq, Ord, Generic)
  deriving anyclass (NFData, Hashable)
instance Show fun => Pretty (ExBudgetCategory fun) where
  pretty = viaShow

instance ExBudgetBuiltin fun (ExBudgetCategory fun) where
  exBudgetBuiltin = BBuiltinApp

{- Note [Show instance for BuiltinRuntime]
We need to be able to print 'CekValue's and for that we need a 'Show' instance for 'BuiltinRuntime',
but functions are not printable and hence we provide a dummy instance.
-}

-- See Note [Show instance for BuiltinRuntime].
instance Show (BuiltinRuntime (CekValue uni fun ann)) where
  show _ = "<builtin_runtime>"

{-| A LIFO stack of 'CekValue's, used to record multiple arguments that need to be pushed
onto the context in reverse order.  Currently used by 'FrameConstr' for collecting the
elements of a 'Constr' as it is cheap to prepend new elements in 'ArgStack'. -}
data ArgStack uni fun ann
  = NilStack
  | ConsStack !(CekValue uni fun ann) !(ArgStack uni fun ann)

{-| A non-empty variant of 'ArgStack', used in 'FrameAwaitFunValueN' to store arguments
that will be applied to a term. More efficient than 'ArgStack', since this saves one
evaluation cycle by ensuring there is no 'NilStack'. -}
data ArgStackNonEmpty uni fun ann
  = LastStackNonEmpty !(CekValue uni fun ann)
  | ConsStackNonEmpty !(CekValue uni fun ann) !(ArgStackNonEmpty uni fun ann)

{-| An alternative version of 'ArgStack' that uses 'ArgNonEmptyStack' when non-empty.
Used in 'VConstr'. Once all evaluated elements of 'Constr' is collecting to 'ArgStack'
in 'FrameConstr', the collected elements gets reversed and put into 'VConstr' as
`EmptyOrMultiStack`. 'VConstr' using `EmptyOrMultiStack` is more efficient than 'ArgStack' when casing,
since 'FrameAwaitFunValueN' can be dispatched with a single pattern match. -}
data EmptyOrMultiStack uni fun ann
  = EmptyStack
  | MultiStack !(ArgStackNonEmpty uni fun ann)

deriving stock instance
  (GShow uni, Everywhere uni Show, Show fun, Show ann, Closed uni)
  => Show (ArgStack uni fun ann)
deriving stock instance
  (GShow uni, Everywhere uni Show, Show fun, Show ann, Closed uni)
  => Show (EmptyOrMultiStack uni fun ann)
deriving stock instance
  (GShow uni, Everywhere uni Show, Show fun, Show ann, Closed uni)
  => Show (ArgStackNonEmpty uni fun ann)

-- 'Values' for the modified CEK machine.
data CekValue uni fun ann
  = -- This bang gave us a 1-2% speed-up at the time of writing.
    VCon !(Some (ValueOf uni))
  | VDelay !(NTerm uni fun ann) !(CekValEnv uni fun ann)
  | VLamAbs !NamedDeBruijn !(NTerm uni fun ann) !(CekValEnv uni fun ann)
  | {-| A partial builtin application, accumulating arguments for eventual full application.
    We don't need a 'CekValEnv' here unlike in the other constructors, because 'VBuiltin'
    values always store their corresponding 'Term's fully discharged, see the comments at
    the call sites (search for 'VBuiltin'). -}
    VBuiltin
      !fun
      {-^ So that we know, for what builtin we're calculating the cost. We can sneak this into
      'BuiltinRuntime', so that we don't need to store it here, but somehow doing so was
      consistently slowing evaluation down by half a percent. Might be noise, might be not, but
      at least we know that removing this @fun@ is not helpful anyway. See this commit reversing
      the change: https://github.com/IntersectMBO/plutus/pull/4778/commits/86a3e24ca3c671cc27c6f4344da2bcd14f961706 -}
      (NTerm uni fun ())
      {-^ This must be lazy. It represents the fully discharged partial application of the builtin
      function that we're going to run when it's fully saturated.  We need the 'Term' to be able
      to return it in case full saturation is never achieved and a partial application needs to
      be returned in the result. The laziness is important, because the arguments are discharged
      values and discharging is expensive, so we don't want to do it unless we really have
      to. Making this field strict resulted in a 3-4.5% slowdown at the time of writing. -}
      !(BuiltinRuntime (CekValue uni fun ann))
      {-^ The partial application and its costing function.
      Check the docs of 'BuiltinRuntime' for details.
      | A constructor value, including fully computed arguments and the tag. -}
  | VConstr {-# UNPACK #-} !Word64 !(EmptyOrMultiStack uni fun ann)

deriving stock instance
  (GShow uni, Everywhere uni Show, Show fun, Show ann, Closed uni)
  => Show (CekValue uni fun ann)

type CekValEnv uni fun ann = Env.RAList (CekValue uni fun ann)

{-| The CEK machine is parameterized over a @spendBudget@ function. This makes the budgeting machinery extensible
and allows us to separate budgeting logic from evaluation logic and avoid branching on the union
of all possible budgeting state types during evaluation. -}
newtype CekBudgetSpender uni fun s = CekBudgetSpender
  { unCekBudgetSpender :: ExBudgetCategory fun -> ExBudget -> CekM uni fun s ()
  }

-- General enough to be able to handle a spender having one, two or any number of 'STRef's
-- under the hood.
-- | Runtime budgeting info.
data ExBudgetInfo cost uni fun s = ExBudgetInfo
  { _exBudgetModeSpender :: !(CekBudgetSpender uni fun s)
  -- ^ A spending function.
  , _exBudgetModeGetFinal :: !(ST s cost)
  -- ^ For accessing the final state.
  , _exBudgetModeGetCumulative :: !(ST s ExBudget)
  -- ^ For accessing the cumulative budget.
  }

class ThrowableBuiltins uni fun => InitBudgeting cost uni fun where
  -- | Configuration for a budgeting mode that reports @cost@.
  data ExBudgetMode cost uni fun

  -- | Allocate fresh budget state for one run of either CEK machine.
  initBudgeting :: ExBudgetMode cost uni fun -> ST s (ExBudgetInfo cost uni fun s)

{- Note [Cost slippage]
Tracking the budget usage for every step in the machine adds a lot of overhead. To reduce this,
we adopt a technique which allows some overshoot of the budget ("slippage"), but only a bounded
amount.

To do this we:
- Track all the machine steps of all kinds in an set of counters in a 'StepCounter'
- Actually "spend" the budget when we've done more than some fixed number of steps, or at the end.

This saves a *lot* of time, at the cost of potentially overshooting the budget by slippage*step_cost,
which is okay so long as we bound the slippage appropriately.

Note that we're only proposing to do this for machine steps, since it's plausible that we can track
them in an optimized way. Builtins are more complicated (and infrequent), so we can just budget them
properly when we hit them.

There are two options for how to bound the slippage:
1. As a fixed number of steps
2. As a proportion of the overall budget

Option 2 initially seems much better as a bound: if we run N scripts with an overall budget of B, then
the potential overrun from 1 is N*slippage, whereas the overrun from 2 is B*slippage. That is, 2
says we always overrun by a fraction of the total amount of time you were expecting, whereas 1 says
it depends how many scripts you run... so if I send you a lot of small scripts, I could cause a lot
of overrun.

However, it turns out (empirically) that we can pick a number for 1 that gives us most of the speedup, but such
that the maximum overrun is negligible (e.g. much smaller than the "startup cost"). So in the end
we opted for option 1, which also happens to be simpler to implement.
-}

{- Note [Structure of the step counter]
The step counter is kept in a 'MutablePrimArray', which is a fast way of storing a bunch of
mutable 'Word8's.
This suits our purposes, as we need one counter for every step type, and one for the total number.

We keep the counters for each step in the first indices, so we can index them simply by using
the 'Enum' instance of 'StepKind', and the total counter in the last index.
-}

{- Note [Spending accumulated budgets]
The CEK machine counts steps as it runs and charges for them in batches.
'spendAccumulatedBudget' does this by calling 'spend' for each counter and then resetting
the counters. The pragmas on 'spend', 'scaleBudget' and 'spendAccumulatedBudget' affect how
GHC compiles this code, and choosing them makes a noticeable difference to evaluation speed.

The counters are visited by 'iforCounter_', which uses 'upwardsM'. The number of counters
is known at compile time, so GHC can replace the loop with a separate call for each counter.
This is called unrolling the loop. Once that has happened, each call has a known counter
index, and GHC can simplify the code for that particular kind of step.

An ordinary INLINE pragma on 'spend' gets in the way of this. GHC inlines 'spend' into the
function passed to the loop before the loop has been unrolled. That function then becomes
too large for GHC to inline at each call. Instead, GHC allocates a closure for it each time
we spend the accumulated budget. The closure holds the counter array, the budget spender
and all the step costs. With GHC 9.6.7 on a 64-bit platform, this costs 168 bytes per batch.
The array itself is not copied when it is frozen; these bytes are for the closure.

Using NOINLINE on 'spend' avoids that allocation, but GHC still has to call a general
function for each counter. That function works out the kind of step from the counter index
and looks up its cost every time it is called.

INLINE [0] on 'spend' gives us both improvements. It delays inlining until GHC's final
simplifier phase, by which point the loop has been unrolled. GHC now knows which counter
each call is for, so it can work out the step kind and select its CPU and memory costs at
compile time. It can also use a 'BStep' value created once rather than build one at runtime,
and remove the call for the total counter, which is not charged separately.

There is another benefit here because the budget calculations are lazy. Each calculation
only needs to hold onto the CPU cost, the memory cost and the counter value for its step.
It no longer needs to hold onto all the step costs and work out which ones to use later.
We still charge the individual step counters in the same order, including counters that
are zero.

We use a separate NOINLINE function, 'scaleBudget', to multiply a step's cost by its count.
Without it, inlining 'spend' would also inline 'stimes' at every call. That would give us
many copies of the multiplication code and its overflow checks. Keeping this arithmetic
in 'scaleBudget' lets the calls share it while GHC still simplifies the choice of step
kind and cost in 'spend'. The arithmetic saturates on overflow, just as 'stimes' does.

The way 'scaleBudget' is written matters too. Its 'Word8' argument type lets GHC simplify
the numeric conversion in 'stimes'. Its explicit, strict arguments let GHC generate a worker
that takes the count and both costs as unboxed numbers and returns two unboxed costs:

    Word8# -> Int64# -> Int64# -> (# Int64#, Int64# #)

Writing @scaleBudget = stimes@ instead left the count boxed in the generated code.
The budget spender still needs a boxed 'ExBudget', so we still construct that value.

'spendAccumulatedBudget' itself is NOINLINE because inlining it puts a copy of the whole
unrolled loop in each CEK function that calls it. This has caused performance regressions
in the past. OPAQUE also prevents inlining, but it stops GHC from making another useful
change: the generated worker does not need to return '()' because the caller never uses it.
With NOINLINE, GHC can return just the state token, which it uses to keep state changes in
order. With OPAQUE, it returns an unboxed pair containing the state token and '()'.
Removing the unused result saves instructions in the function and its callers. It does
not save any heap allocation, since neither the unboxed pair nor the static '()' value
requires an allocation.
-}

-- So that we don't need to update 'NumberOfStepCounters' manually, which would be extremely
-- error-prone and has caused a bug in the past.
type CountConstructorsEnum :: (GHC.Type -> GHC.Type) -> Nat
type family CountConstructorsEnum rep where
  CountConstructorsEnum U1 = 1
  CountConstructorsEnum (M1 _ _ f) = CountConstructorsEnum f
  CountConstructorsEnum (f :+: g) = CountConstructorsEnum f + CountConstructorsEnum g
  CountConstructorsEnum V1 = TypeError ('Text "Cannot be empty")
  CountConstructorsEnum (f :*: g) = TypeError ('Text "Cannot be a non-enumeration type")
  CountConstructorsEnum (K1 _ _) = TypeError ('Text "Cannot be a non-enumeration type")
  CountConstructorsEnum (Rec1 _) = TypeError ('Text "Cannot be a non-enumeration type")
  CountConstructorsEnum Par1 =
    TypeError ('Text "If you really want a parameterized type, handle this clause")

{-| The number of step counters that we need, should be the same as the number of constructors
of 'StepKind'. -}
type NumberOfStepCounters = CountConstructorsEnum (Rep StepKind)

{-| The total number of counters that we need, one extra for the total counter.
See Note [Structure of the step counter] -}
type CounterSize = NumberOfStepCounters + 1

{-| The index at which the total step counter is kept.
See Note [Structure of the step counter] -}
type TotalCountIndex = NumberOfStepCounters

type Slippage = Word8

-- See Note [Cost slippage]
-- | The default number of slippage (in machine steps) to allow.
defaultSlippage :: Slippage
defaultSlippage = 200

{- Note [DList-based emitting]
Instead of emitting log lines one by one, we have a 'DList' of them in the type of emitters
(see 'CekEmitter'). That 'DList' comes from 'Emitter' and allows the latter to be an efficient
monad for logging. We leak this implementation detail in the type of emitters, because it's the
most efficient way of doing emitting, see
https://github.com/IntersectMBO/plutus/pull/4421#issuecomment-1059186586
-}

-- See Note [DList-based emitting].
-- | The CEK machine is parameterized over an emitter function, similar to 'CekBudgetSpender'.
type CekEmitter uni fun s = DList.DList Text -> CekM uni fun s ()

-- | Runtime emitter info, similar to 'ExBudgetInfo'.
data CekEmitterInfo uni fun s = CekEmitterInfo
  { _cekEmitterInfoEmit :: !(CekEmitter uni fun s)
  , _cekEmitterInfoGetFinal :: !(ST s [Text])
  }

-- | An emitting mode to execute the CEK machine in, similar to 'ExBudgetMode'.
newtype EmitterMode uni fun = EmitterMode
  { unEmitterMode :: forall s. ST s ExBudget -> ST s (CekEmitterInfo uni fun s)
  }

{- Note [Implicit parameters in the machine]
The traditional way to pass context into a function is to use 'ReaderT'. However, 'ReaderT' has some
disadvantages.
- It requires threading through the context even where you don't need it (every monadic bind)
- It *can* often be optimized away, but this requires GHC to be somewhat clever and do a lot of
  case-of-case to lift all the arguments out.

Moreover, if your context is global (i.e. constant across the lifetime of the monad, i.e. you don't
need 'local'), then you're buying some extra power (the ability to pass in a different context somewhere
deep inside the computation) which you don't need.

There are three main alternatives:
- Explicit function parameters. Simple, doesn't get tied up in the Monad operations, *does* still
present the appearance of letting you do 'local'. But a bit cluttered.
- Implicit parameters. A bit esoteric, can be bundled up into a constraint synonym and just piped to
where they're needed, essentially the same as explicit parameters in terms of runtime.
- Constraints via 'reflection'. Quite esoteric, *does* get you global parameters (within their scope),
bit of a hassle threading around all the extra type parameters.

We're using implicit parameters for now, which seems to strike a good balance of speed and convenience.
I haven't tried 'reflection' in detail, but I believe the main thing it would do is to make the parameters
global - but we already have this for most of the hot functions by making them all local definitions, so
they don't actually take the context as an argument even at the source level.
-}

-- | Implicit parameter for the builtin runtime.
type GivenCekRuntime uni fun ann = (?cekRuntime :: BuiltinsRuntime fun (CekValue uni fun ann))

type GivenCekCaserBuiltin uni = (?cekCaserBuiltin :: CaserBuiltin uni)

-- | Implicit parameter for the log emitter reference.
type GivenCekEmitter uni fun s = (?cekEmitter :: CekEmitter uni fun s)

-- | Implicit parameter for budget spender.
type GivenCekSpender uni fun s = (?cekBudgetSpender :: CekBudgetSpender uni fun s)

type GivenCekSlippage = (?cekSlippage :: Slippage)
type GivenCekStepCounter s = (?cekStepCounter :: StepCounter CounterSize s)
type GivenCekCosts = (?cekCosts :: CekMachineCosts)

-- | Constraint requiring all of the machine's implicit parameters.
type GivenCekReqs uni fun ann s =
  ( GivenCekRuntime uni fun ann
  , GivenCekCaserBuiltin uni
  , GivenCekEmitter uni fun s
  , GivenCekSpender uni fun s
  , GivenCekSlippage
  , GivenCekStepCounter s
  , GivenCekCosts
  )

data CekUserError
  = -- | 'Case' over a value of a built-in type failed.
    CekCaseBuiltinError Text
  | -- | The final overspent (i.e. negative) budget.
    CekOutOfExError !ExRestrictingBudget
  | -- | Error has been called or a builtin application has failed
    CekEvaluationFailure
  deriving stock (Show, Eq, Generic)
  deriving anyclass (NFData)

type CekM :: (GHC.Type -> GHC.Type) -> GHC.Type -> GHC.Type -> GHC.Type -> GHC.Type

-- | The monad the CEK machine runs in.
newtype CekM uni fun s a = CekM
  { unCekM :: ST s a
  }
  deriving newtype (Functor, Applicative, Monad, PrimMonad)

-- | The CEK machine-specific 'EvaluationException'.
type CekEvaluationException name uni fun =
  EvaluationException (MachineError fun) CekUserError (Term name uni fun ())

instance BuiltinErrorToEvaluationError (MachineError fun) CekUserError where
  builtinErrorToEvaluationError (BuiltinUnliftingEvaluationError err) =
    bimap UnliftingMachineError (const CekEvaluationFailure) $ unUnliftingEvaluationError err
  builtinErrorToEvaluationError BuiltinEvaluationFailure =
    OperationalError CekEvaluationFailure
  {-# INLINE builtinErrorToEvaluationError #-}

{- Note [Throwing exceptions in ST]
This note represents MPJ's best understanding right now, might be wrong.

We use a moderately evil trick to throw exceptions in ST, but unlike the evil trick for catching them, it's hidden.

The evil is that the 'MonadThrow' instance for 'ST' uses 'unsafeIOToST . throwIO'! Sneaky! The author has marked it
"Trustworthy", no less. However, I believe this to be safe for basically the same reasons as our trick to catch
exceptions is safe, see Note [Catching exceptions in ST]
-}

{- Note [Catching exceptions in ST]
This note represents MPJ's best understanding right now, might be wrong.

We use a moderately evil trick to catch exceptions in ST. This uses the unsafe ST <-> IO conversion functions to go into IO,
catch the exception, and then go back into ST.

Why is this okay? Recall that IO ~= ST RealWorld, i.e. it is just ST with a special thread token. The unsafe conversion functions
just coerce from one to the other. So the thread token remains the same, it's just that we'll potentially leak it from ST, and we don't
get ordering guarantees with other IO actions.

But in our case this is okay, because:

1. We do not leak the original ST thread token, since we only pass it into IO and then immediately back again.
2. We don't have ordering guarantees with other IO actions, but we don't care because we don't do any side effects, we only catch a single kind of exception.
3. We *do* have ordering guarantees between the throws inside the ST action and the catch, since they are ultimately using the same thread token.
-}

{-| Construct a 'Term' from the 'CekVal' and feed it to
'throwErrorWithCause' as the cause of the failure. -}
throwErrorWithValue
  :: ThrowableBuiltins uni fun
  => EvaluationError (MachineError fun) CekUserError
  -> CekValue uni fun ann
  -> CekM uni fun s x
throwErrorWithValue err value = throwErrorWithCause err $ case value of
  VCon val -> Constant () val
  VDelay body _ -> Delay () (void body)
  VLamAbs name body _ -> LamAbs () name (void body)
  VBuiltin fun _ _ -> Builtin () fun
  VConstr tag _ -> Constr () tag []

instance
  ThrowableBuiltins uni fun
  => MonadError (CekEvaluationException NamedDeBruijn uni fun) (CekM uni fun s)
  where
  -- See Note [Throwing exceptions in ST].
  throwError = CekM . throwM

  -- See Note [Catching exceptions in ST].
  catchError
    :: forall a
     . CekM uni fun s a
    -> (CekEvaluationException NamedDeBruijn uni fun -> CekM uni fun s a)
    -> CekM uni fun s a
  a `catchError` h =
    -- Here in addition to catching 'CekEvaluationException' we also catch common GHC exceptions
    -- in case one of them somehow gets triggered during script execution (which would be a bug
    -- on our side). We could probably use @enclosed-exceptions@, but spawning a thread per
    -- script is expensive. We could also use type-based disambiguation like @unliftio@ does,
    -- but it fails if an exception whose type indicates that it's a sync one gets thrown in an
    -- async way.
    -- Alexey Kuleshevich told us that the node catches exceptions anyway, so what we're doing
    -- here is for easing debugging and error reporting, it's not a proper safety measure. Hence
    -- catching several common exception types is enough.
    CekM . unsafeIOToST $
      aIO
        `catches` [ Handler hIO
                  , panicHandler @IOError
                  , panicHandler @Exception.ErrorCall
                  , panicHandler @Exception.ArithException
                  , panicHandler @Exception.ArrayException
                  ]
    where
      aIO = unsafeRunCekM a
      hIO = unsafeRunCekM . h

      -- Unsafely run a 'CekM' computation in the 'IO' monad by converting the underlying 'ST' to
      -- it.
      unsafeRunCekM :: CekM uni fun s a -> IO a
      unsafeRunCekM = unsafeSTToIO . unCekM

      panicHandler :: forall e. Exception e => Handler IO a
      panicHandler =
        Handler $ \(err :: e) ->
          hIO $
            ErrorWithCause
              (StructuralError . PanicMachineError $ displayException err)
              Nothing

instance Pretty CekUserError where
  pretty (CekCaseBuiltinError err) =
    vcat
      [ "'case' over a value of a built-in type failed with"
      , pretty err
      ]
  pretty (CekOutOfExError (ExRestrictingBudget res)) =
    cat
      [ "The machine terminated part way through evaluation due to overspending the budget."
      , "The budget when the machine terminated was:"
      , pretty res
      , "Negative numbers indicate the overspent budget; note that this only indicates the budget that was needed for the next step, not to run the program to completion."
      ]
  pretty CekEvaluationFailure =
    "The machine terminated because of an error, either from a built-in function or from an explicit use of 'error'."

argNonEmptyStackToList :: ArgStackNonEmpty uni fun ann -> [CekValue uni fun ann]
argNonEmptyStackToList (LastStackNonEmpty val) = [val]
argNonEmptyStackToList (ConsStackNonEmpty val stack) = val : argNonEmptyStackToList stack

-- | Convert the given 'EmptyOrMultiStack to a list.
argStackToList :: EmptyOrMultiStack uni fun ann -> [CekValue uni fun ann]
argStackToList EmptyStack = []
argStackToList (MultiStack stack) = argNonEmptyStackToList stack

-- | The result of 'dischargeCekValue'.
data DischargeResult uni fun
  = DischargeConstant (Some (ValueOf uni))
  | DischargeNonConstant (NTerm uni fun ())

deriving stock instance
  (GShow uni, Everywhere uni Show, Show fun, Closed uni)
  => Show (DischargeResult uni fun)

deriving stock instance
  (GEq uni, Everywhere uni Eq, Eq fun, Closed uni)
  => Eq (DischargeResult uni fun)

instance (PrettyUni uni, Pretty fun) => PrettyBy PrettyConfigPlc (DischargeResult uni fun) where
  prettyBy cfg = prettyBy cfg . dischargeResultToTerm

dischargeResultToTerm :: DischargeResult uni fun -> NTerm uni fun ()
dischargeResultToTerm (DischargeConstant val) = Constant () val
dischargeResultToTerm (DischargeNonConstant term) = term

{-| Convert a 'CekValue' into a 'Term' by replacing all bound variables with the terms
they're bound to (which themselves have to be obtained by recursively discharging values). -}
dischargeCekValue :: forall uni fun ann. CekValue uni fun ann -> DischargeResult uni fun
dischargeCekValue (VCon val) = DischargeConstant val
dischargeCekValue value0 = DischargeNonConstant $ goValue value0
  where
    goValue :: CekValue uni fun ann -> NTerm uni fun ()
    goValue = \case
      VCon val -> Constant () val
      VDelay body env -> Delay () $ goValEnv env 0 body
      VLamAbs (NamedDeBruijn n _ix) body env ->
        -- The index on the binder is meaningless, we put @0@ by convention, see 'Binder'.
        LamAbs () (NamedDeBruijn n deBruijnInitIndex) $ goValEnv env 1 body
      -- We only return a discharged builtin application when (a) it's being returned by the
      -- machine, or (b) it's needed for an error message.
      -- @term@ is fully discharged, so we can return it directly without any further discharging.
      VBuiltin _ term _ -> term
      VConstr ind args -> Constr () ind . map goValue $ argStackToList args

    -- Instantiate all the free variables of a term by looking them up in an environment.
    -- Mutually recursive with @goValue@.
    goValEnv :: CekValEnv uni fun ann -> Word64 -> NTerm uni fun ann -> NTerm uni fun ()
    goValEnv env = go
      where
        -- @shift@ is just a counter that measures how many lambda-abstractions we have descended
        -- into so far.
        go :: Word64 -> NTerm uni fun ann -> NTerm uni fun ()
        go !shift = \case
          LamAbs _ name body -> LamAbs () name $ go (shift + 1) body
          Var _ named@(NamedDeBruijn _ (coerce -> idx)) ->
            if shift >= idx
              -- the index n is less-than-or-equal than the number of lambdas we have descended
              -- this means that n points to a bound variable, so we don't discharge it.
              then Var () named
              else
                maybe
                  -- var is free, leave it alone
                  (Var () named)
                  -- var is in the env, discharge its value
                  goValue
                  -- index relative to (as seen from the point of view of) the environment
                  (Env.indexOne env $ idx - shift)
          Apply _ fun arg -> Apply () (go shift fun) $ go shift arg
          Delay _ term -> Delay () $ go shift term
          Force _ term -> Force () $ go shift term
          Constant _ val -> Constant () val
          Builtin _ fun -> Builtin () fun
          Error _ -> Error ()
          Constr _ ind args -> Constr () ind $ map (go shift) args
          Case _ scrut alts -> Case () (go shift scrut) $ fmap (go shift) alts

instance (PrettyUni uni, Pretty fun) => PrettyBy PrettyConfigPlc (CekValue uni fun ann) where
  prettyBy cfg = prettyBy cfg . dischargeResultToTerm . dischargeCekValue

type instance UniOf (CekValue uni fun ann) = uni

instance HasConstant (CekValue uni fun ann) where
  asConstant (VCon val) = pure val
  asConstant _ = throwError notAConstant
  {-# INLINE asConstant #-}

  fromConstant = VCon
  {-# INLINE fromConstant #-}

{-|
The context in which the machine operates.

Morally, this is a stack of frames, but we use the "intrusive list" representation so that
we can match on context and the top frame in a single, strict pattern match. -}
data Context uni fun ann
  = -- | @[V _]@
    FrameAwaitArg !(CekValue uni fun ann) !(Context uni fun ann)
  | -- | @[_ N]@
    FrameAwaitFunTerm !(CekValEnv uni fun ann) !(NTerm uni fun ann) !(Context uni fun ann)
  | -- | @[_ V]@
    FrameAwaitFunConN !(Spine (Some (ValueOf uni))) !(Context uni fun ann)
  | -- | @[_ V1 .. Vn]@
    FrameAwaitFunValueN !(ArgStackNonEmpty uni fun ann) !(Context uni fun ann)
  | {-| @(force _)@
    See Note [Accumulators for terms] -}
    FrameForce !(Context uni fun ann)
  | -- | @(constr i V0 ... Vj-1 _ Nj ... Nn)@
    FrameConstr
      !(CekValEnv uni fun ann)
      {-# UNPACK #-} !Word64
      ![NTerm uni fun ann]
      !(ArgStack uni fun ann)
      !(Context uni fun ann)
  | -- | @(case _ C0 .. Cn)@
    FrameCases
      !(CekValEnv uni fun ann)
      -- See Note [Case branch arrays].
      {-# UNPACK #-} !(Array (NTerm uni fun ann))
      !(Context uni fun ann)
  | NoFrame

deriving stock instance
  (GShow uni, Everywhere uni Show, Show fun, Show ann, Closed uni)
  => Show (Context uni fun ann)

-- See Note [ExMemoryUsage instances for non-constants].
instance (Closed uni, uni `Everywhere` ExMemoryUsage) => ExMemoryUsage (CekValue uni fun ann) where
  memoryUsage = \case
    VCon c -> memoryUsage c
    VDelay {} -> singletonRose 1
    VLamAbs {} -> singletonRose 1
    VBuiltin {} -> singletonRose 1
    VConstr {} -> singletonRose 1
  {-# INLINE memoryUsage #-}

{- Note [ArgStack vs Spine]
We use 'ArgStack' for collecting the arguments of a constructor to later pass it to the function in
the appropriate branch. Originally, all arguments of a constructor are terms and hence before we can
pass them to a function they need to be evaluated to values, which means that in case of the CEK
machine the evaluated arguments are going to be reversed: you evaluate the first argument and put
the result into a 'FrameConstr', then the second one and put it in a 'FrameConstr' again, this time
prepending it to the one that is already there etc -- in the end you get the arguments in reversed
order.

But in case of 'Spine' the builtins machinery directly produces values, not terms. Meaning, a
'Spine' that we get from the builtins machinery isn't reversed, hence we can pass its contents
directly to the head of the application. Which is why 'transferSpine' is a right fold.
-}

runCekM
  :: forall cost uni fun ann
   . InitBudgeting cost uni fun
  => MachineParameters CekMachineCosts fun (CekValue uni fun ann)
  -> ExBudgetMode cost uni fun
  -> EmitterMode uni fun
  -> (forall s. GivenCekReqs uni fun ann s => CekM uni fun s (DischargeResult uni fun))
  -> CekReport cost NamedDeBruijn uni fun
runCekM
  (MachineParameters caser (MachineVariantParameters costs runtime))
  mode
  (EmitterMode getEmitterMode)
  a = runST $ do
    ExBudgetInfo {_exBudgetModeSpender, _exBudgetModeGetFinal, _exBudgetModeGetCumulative} <-
      initBudgeting mode
    CekEmitterInfo {_cekEmitterInfoEmit, _cekEmitterInfoGetFinal} <-
      getEmitterMode _exBudgetModeGetCumulative
    ctr <- newCounter (Proxy @CounterSize)
    let ?cekRuntime = runtime
        ?cekCaserBuiltin = caser
        ?cekEmitter = _cekEmitterInfoEmit
        ?cekBudgetSpender = _exBudgetModeSpender
        ?cekCosts = costs
        ?cekSlippage = defaultSlippage
        ?cekStepCounter = ctr
    res <-
      unCekM (tryError a) <&> \case
        Left err -> CekFailure err
        Right (DischargeConstant val) -> CekSuccessConstant val
        Right (DischargeNonConstant term) -> CekSuccessNonConstant term
    st <- _exBudgetModeGetFinal
    logs <- _cekEmitterInfoGetFinal
    pure $ CekReport res st logs
{-# INLINE runCekM #-}

{- Note [Forcing CEK values before pattern matching]
The first equations of 'returnStep' and 'applyStep' use pattern guards so that
the bang on the last argument takes effect before we match on a constructor. Even
when the guard fails, the value is already in WHNF for the remaining equations.

For example, consider what happens if we match on the context first in 'returnStep'.

    returnStep computeCekGo _ _ _ (FrameAwaitFunTerm env arg ctx) fun =
      computeCekGo (FrameAwaitArg fun ctx) env arg

'FrameAwaitArg' is strict in @fun@. By the time we force @fun@, we have unpacked
the frame and need to keep @env@, @arg@ and @ctx@ live across a possible call.
GHC 9.6.7 saves all three on the stack before it even checks whether @fun@ is
already evaluated. Forcing the value first lets us keep just the pointer to the
frame across that call. When the caller has just constructed the value, GHC can
also eliminate the check altogether.

Every caller of 'applyStep' already has an evaluated @arg@. So why does
it help to put a bang on @arg@? The placement of the bang determines where
GHC checks whether @arg@ is evaluated.

Suppose we put @!arg@ only in the 'VLamAbs' and 'VBuiltin' equations.
The error case ignores @arg@, so GHC can't require callers to evaluate it.
It generates a check inside each of the two equations that need @arg@,
even though those checks always succeed.

With @!arg@ before the guard, we force @arg@ even if the guard fails.
GHC can now require callers to pass an evaluated @arg@, so it drops both
checks inside 'applyStep'. At each call site, GHC can see that @arg@
is already evaluated, so it generates no check there either.
-}

{- Note [CEK transition continuations]
The module enables @-O2@ because these transitions rely on SpecConstr, which is disabled
at Cabal's default optimization level, @-O1@. Setting @-fspec-constr-count@ only changes
the specialization limit; it does not enable the pass.

Each computing, returning, forcing, application and builtin step takes its outgoing
operations as arguments. The steps inline before the recursive workers become join points,
so their unfoldings do not capture those workers. Computing exposes the value constructors
it produces to returning; SpecConstr also specializes recursive returns for known values.

The completed constructor argument stack is forced before returning its VConstr. This
preserves the strictness of CekValue and exposes the constructor to specialization across
the recursive return boundary, avoiding an intermediate value allocation.

Application exposes its function-constructor dispatch. This allows computing an argument
under a known lambda or builtin to retain the function's fields across the recursive
computing boundary. Lambda entry also inlines, so applying a lambda with a known remaining
argument stack can jump straight to computing specialized for that stack. Sharing lambda
entry through an opaque worker would instead require boxing the context and redispatching
on it when the body returns. The environment barrier in computing bounds specialization
without hiding the context; see Note [CEK environment specialization barrier].

Builtin saturation and budget spending are exposed, while applying and forcing share
builtinResultRec for handling the result after spending. See Note [CEK builtin result boundary].
Builtin failures report only the builtin name, so this worker does not receive the
discharged application or force term. Budget spending precedes inspecting the builtin
result, and logging preserves its original order. The result worker becomes a local join
point, sharing the machine parameters and jumping straight to returning. A separate
operation that returns a value would introduce argument passing and a call-and-return
boundary before returning can resume.

The workers preserve the strictness of their evaluated inputs, including contexts and
fields extracted from strict constructors. In particular, a strict result-worker context
lets STG retain its evaluatedness across spending and logging, avoiding another evaluation
check before returning. Builtin results, budget-stream tails and builtin term histories
retain their original laziness.

Saturated builtin results use the shared returning worker. Partial builtin applications
can recur with the builtin fields and remaining argument stack, without intermediate value
or frame boxes. This retains specialization of repeated partial applications while sharing
the larger returning code after saturated results.

The computing and returning workers use NOINLINE [0]: they cannot inline before phase 0 but remain
eligible for SpecConstr. Nine specializations permit the seven nonempty context shapes and
the known-lambda and known-builtin argument contexts in computing. Their definitions fully
apply the step functions; partial applications can retain higher-order calls instead of
recursive jumps. The workers stay local, sharing the machine parameters across transitions.
-}

{- Note [CEK builtin result boundary]
Applying a builtin saves its name and the current context across the call to its argument
function. When budget spending is inlined at that call site, GHC can reuse those stack
slots across the budget-spender call and the subsequent evaluation of the builtin result.
Putting spending behind a shared join instead loses that connection: the join saves its
name and context arguments again before calling the spender, even though its callers
already saved them. These extra stores survive native code generation.

The shared boundary therefore comes after spending. builtinResultStep inlines the budget
loop, then calls builtinResultRec to inspect the result and handle success, logs or failure.
The latter is strict in the result constructor, so GHC evaluates that constructor at the
call site before entering the join. This preserves stack-slot reuse while keeping the
result alternatives and their continuations shared. Inlining the entire result handler
would also remove the redundant stores, but would duplicate those alternatives throughout
the computing specializations.

builtinResultRec uses permanent NOINLINE. NOINLINE [0] only delays inlining until phase 0;
from then on, GHC's ordinary size heuristics apply. This handler is small enough that GHC
inlines it in that final phase, duplicating the result alternatives across the callers.
In a GHC 9.6.7 x86-64 comparison of otherwise identical implementations, NOINLINE [0] made
the handler disappear from final STG and produced 298,439 bytes of module .text, whereas
permanent NOINLINE kept the join and produced 276,479 bytes. These figures include inline
information tables; they demonstrate the sharing difference, not a timing improvement.

This differs from the computing and returning workers, whose NOINLINE [0] pragmas permit
the context/value specialization that motivates those boundaries. Here the budget loop is
already exposed, and the result alternatives are deliberately shared. Keeping this handler
opaque preserves all nine computing specializations in the same compiler comparison.

The context and builtin-name arguments retain their evaluatedness across spending and
logging. The result is inspected only after all budgets have been spent; neither the
success value nor the tail of the budget stream is forced early. Permanent NOINLINE still
allows this boundary to become a local join, so it does not introduce an ordinary function
call that returns a value to its caller.
-}

{- Note [CEK environment specialization barrier]
Inlining enterLambda exposes both the remaining context and the environment constructed by
Env.cons. Specializing computeCekRec for a known context can eliminate an intermediate frame
and its dispatch. Specializing it for RAList constructors can instead multiply the computing
workers by environment shapes, increasing code size and using specialization slots that
would otherwise retain useful context and value constructors.

Passing noinline env to computeStep separates these two kinds of information. Its
presence prevents environment inspection in computeStep from directly exposing constructor
scrutiny of the recursive worker's env parameter to SpecConstr. The context and value
constructors remain visible. This is a local barrier in the CEK engine, not a restriction
on specializing RAList operations throughout the library. In particular, Env.cons and
lookupVarName still inline; constructing or looking up an environment does not require a
new ordinary helper call.

The barrier is on the environment passed into computeStep:

    computeStep ... ctx (GHC.noinline env) term

This placement is a specialization policy, not an inherent requirement. A narrower
alternative hides only the freshly extended environment at lambda entry:

    enterLambda !ctx !body !env arg =
      let !env' = Env.cons arg env
       in computeCekRec ctx (GHC.noinline env') body

With computeStep then receiving env directly, known empty environments can specialize
computing through other transitions. In a GHC 9.6.7 x86-64 comparison, keeping the
specialization limit at nine let these Nil workers displace useful context/value workers,
including the known-lambda and known-builtin argument contexts. Validator allocations
increased by 21.5%. That failure alone does not justify hiding every environment: raising
the limit to sixteen retained all nine original computing specializations and all four
returning specializations, adding six Nil computing workers. No nonempty environment
shapes were specialized. Raising the limit to thirty-two produced identical assembly
apart from source-path strings, so expansion was bounded in this experiment.

These extra workers can do useful work. For a closed chain of Force (Delay (...)), Nil
stays known throughout evaluation. The specialized workers omit the environment argument
and its saves/reloads through the shared budget-spending continuations. At 1,000 layers,
this removed 1,998 stack stores and 1,998 reloads, reducing executed instructions by 5.9%
with unchanged allocation. Thus the broader barrier does suppress useful specialization.

However, the extra workers were mostly startup paths in the tested real programs: their
entry blocks ran only three to six times per validator, and their counts did not grow with
the saved sum or primetest input sizes. With the limit raised, allocation, results, budgets
and logs matched across 127 inputs. Executed instructions fell by 0.22% across 89 validators
and by 0.20-0.36% for the two sum variants at size 1,000, but rose by 0.14-0.15% for primetest.
These are instruction counts, not timings. Module native code grew by 17.5% and Core terms
by 20.8%. The shared computing boundary therefore keeps the broader barrier for now: the
narrower alternative is viable, but these small, mixed effects do not establish a general
benefit for its extra code. Neither placement is guaranteed optimal for other workloads
or compiler versions.

The bang on the original env parameter preserves its evaluatedness before the barrier.
This does not defer environment construction or force the argument value stored in it.
GHC's wired-in noinline is erased during CorePrep. With GHC 9.6.7 it survives long enough
to constrain SpecConstr, then disappears before final STG without a runtime call or thunk.
Computing retains the seven nonempty context specializations and the two known-lambda/
known-builtin argument contexts. These are properties of the generated code to check when
changing the compiler or these boundaries: noinline is an inlining barrier, not a general
guarantee about constructor specialization.
-}

type CekCompute uni fun ann s =
  Context uni fun ann
  -> CekValEnv uni fun ann
  -> NTerm uni fun ann
  -> CekM uni fun s (DischargeResult uni fun)

type CekReturn uni fun ann s =
  Context uni fun ann
  -> CekValue uni fun ann
  -> CekM uni fun s (DischargeResult uni fun)

type CekApply uni fun ann s =
  Context uni fun ann
  -> CekValue uni fun ann
  -> CekValue uni fun ann
  -> CekM uni fun s (DischargeResult uni fun)

type CekBuiltin uni fun ann s =
  Context uni fun ann
  -> fun
  -> NTerm uni fun ()
  -> BuiltinRuntime (CekValue uni fun ann)
  -> CekM uni fun s (DischargeResult uni fun)

-- See Note [Compilation peculiarities].
-- | The entering point to the CEK machine's engine.
enterComputeCek
  :: forall uni fun ann s
   . (ThrowableBuiltins uni fun, GivenCekReqs uni fun ann s)
  => Context uni fun ann
  -> CekValEnv uni fun ann
  -> NTerm uni fun ann
  -> CekM uni fun s (DischargeResult uni fun)
enterComputeCek !ctx0 !env0 !term0 =
  computeStep
    computeCekRec
    ( returnStep
        computeCekRec
        returnCekRec
        (forceStep computeCekRec returnCekRec builtinResultStep)
        (applyStep enterLambda returnCekRec builtinResultStep)
    )
    ctx0
    env0
    term0
  where
    computeCekRec :: CekCompute uni fun ann s
    computeCekRec !ctx !env !term =
      -- See Note [CEK environment specialization barrier].
      computeStep
        computeCekRec
        ( returnStep
            computeCekRec
            returnCekRec
            (forceStep computeCekRec returnCekRec builtinResultStep)
            (applyStep enterLambda returnCekRec builtinResultStep)
        )
        ctx
        (GHC.noinline env)
        term
    {-# NOINLINE [0] computeCekRec #-}

    returnCekRec :: CekReturn uni fun ann s
    returnCekRec !ctx val =
      ( returnStep
          computeCekRec
          returnCekRec
          (forceStep computeCekRec returnCekRec builtinResultStep)
          (applyStep enterLambda returnCekRec builtinResultStep)
      )
        ctx
        val
    {-# NOINLINE [0] returnCekRec #-}

    enterLambda
      :: Context uni fun ann
      -> NTerm uni fun ann
      -> CekValEnv uni fun ann
      -> CekValue uni fun ann
      -> CekM uni fun s (DischargeResult uni fun)
    enterLambda !ctx !body !env arg = computeCekRec ctx (Env.cons arg env) body
    {-# INLINE enterLambda #-}

    computeStep
      :: CekCompute uni fun ann s
      -> CekReturn uni fun ann s
      -> CekCompute uni fun ann s
    computeStep _ returnCekGo !ctx !env (Var _ varName) = do
      stepAndMaybeSpend BVar
      val <- lookupVarName varName env
      returnCekGo ctx val
    -- s ; ρ ▻ con c  ↦  s ◅ con c
    computeStep _ returnCekGo !ctx !_ (Constant _ val) = do
      stepAndMaybeSpend BConst
      returnCekGo ctx (VCon val)
    -- s ; ρ ▻ lam x L  ↦  s ◅ lam x (L , ρ)
    computeStep _ returnCekGo !ctx !env (LamAbs _ name body) = do
      stepAndMaybeSpend BLamAbs
      returnCekGo ctx (VLamAbs name body env)
    -- s ; ρ ▻ delay L  ↦  s ◅ delay (L , ρ)
    computeStep _ returnCekGo !ctx !env (Delay _ body) = do
      stepAndMaybeSpend BDelay
      returnCekGo ctx (VDelay body env)
    -- s ; ρ ▻ force T  ↦  s , force _ ; ρ ▻ L
    computeStep computeCekGo _ !ctx !env (Force _ body) = do
      stepAndMaybeSpend BForce
      computeCekGo (FrameForce ctx) env body
    -- s ; ρ ▻ [L M]  ↦  s , [_ (M,ρ)]  ; ρ ▻ L
    computeStep computeCekGo _ !ctx !env (Apply _ fun arg) = do
      stepAndMaybeSpend BApply
      computeCekGo (FrameAwaitFunTerm env arg ctx) env fun
    -- s ; ρ ▻ builtin bn  ↦  s ◅ builtin bn arity arity [] [] ρ
    computeStep _ returnCekGo !ctx !_ (Builtin _ bn) = do
      stepAndMaybeSpend BBuiltin
      let meaning = lookupBuiltin bn ?cekRuntime
      -- 'Builtin' is fully discharged.
      returnCekGo ctx (VBuiltin bn (Builtin () bn) meaning)
    -- s ; ρ ▻ constr I T0 .. Tn  ↦  s , constr I _ (T1 ... Tn, ρ) ; ρ ▻ T0
    computeStep computeCekGo returnCekGo !ctx !env (Constr _ i es) = do
      stepAndMaybeSpend BConstr
      case es of
        (t : rest) -> computeCekGo (FrameConstr env i rest NilStack ctx) env t
        [] -> returnCekGo ctx (VConstr i EmptyStack)
    -- s ; ρ ▻ case S C0 ... Cn  ↦  s , case _ (C0 ... Cn, ρ) ; ρ ▻ S
    computeStep computeCekGo _ !ctx !env (Case _ scrut (Array cs)) = do
      stepAndMaybeSpend BCase
      computeCekGo (FrameCases env (Array cs) ctx) env scrut
    -- s ; ρ ▻ error  ↦  <> A
    computeStep _ _ !_ !_ (Error _) =
      throwErrorWithCause (OperationalError CekEvaluationFailure) (Error ())
    {-# INLINE computeStep #-}

    returnStep
      :: CekCompute uni fun ann s
      -> CekReturn uni fun ann s
      -> CekReturn uni fun ann s
      -> CekApply uni fun ann s
      -> CekReturn uni fun ann s
    -- The pattern guard is explained in Note [Forcing CEK values before pattern matching].
    returnStep _ _ _ _ ctx !val | NoFrame <- ctx = do
      spendAccumulatedBudget
      pure $ dischargeCekValue val
    -- s , {_ A} ◅ abs α M  ↦  s ; ρ ▻ M [ α / A ]*
    returnStep _ _ forceGo _ (FrameForce ctx) fun = forceGo ctx fun
    -- s , [_ (M,ρ)] ◅ V  ↦  s , [V _] ; ρ ▻ M
    returnStep computeCekGo _ _ _ (FrameAwaitFunTerm argVarEnv arg ctx) fun =
      computeCekGo (FrameAwaitArg fun ctx) argVarEnv arg
    -- s , [(lam x (M,ρ)) _] ◅ V  ↦  s ; ρ [ x  ↦  V ] ▻ M
    -- FIXME (https://github.com/IntersectMBO/plutus-private/issues/1878):
    -- add rule for VBuiltin once it's in the specification.
    returnStep _ _ _ applyGo (FrameAwaitArg fun ctx) arg =
      applyGo ctx fun arg
    -- s , [_ V] ◅ lam x (M,ρ) ↦ s ; ρ [ x  ↦  V ] ▻ M
    returnStep _ _ _ applyGo (FrameAwaitFunConN args ctx) fun =
      -- In the future, if we want to revert back to more general
      -- 'FrameAwaitFunValue (CekValue uni fun ann)', we can use optimization proposed in
      -- https://github.com/IntersectMBO/plutus/pull/7288.  #7288 have almost equivalent
      -- performance improvement as using 'FrameAwaitFunConN' while keeping more general
      -- 'FrameAwaitFunValue'.
      case args of
        SpineLast arg -> applyGo ctx fun (VCon arg)
        SpineCons arg rest -> applyGo (FrameAwaitFunConN rest ctx) fun (VCon arg)
    -- s , [_ V1 .. Vn] ◅ lam x (M,ρ)  ↦  s , [_ V2 .. Vn]; ρ [ x  ↦  V1 ] ▻ M
    returnStep _ _ _ applyGo (FrameAwaitFunValueN args ctx) fun =
      case args of
        LastStackNonEmpty arg ->
          applyGo ctx fun arg
        ConsStackNonEmpty arg rest ->
          applyGo (FrameAwaitFunValueN rest ctx) fun arg
    -- s , constr I V0 ... Vj-1 _ (Tj+1 ... Tn, ρ) ◅ Vj
    --   ↦ s , constr i V0 ... Vj _ (Tj+2 ... Tn, ρ) ; ρ ▻ Tj+1
    returnStep computeCekGo returnCekGo _ _ (FrameConstr env i todo done ctx) e = do
      case todo of
        (next : todo') -> computeCekGo (FrameConstr env i todo' (ConsStack e done) ctx) env next
        [] ->
          let go acc NilStack = acc
              go acc (ConsStack x xs) = go (ConsStackNonEmpty x acc) xs
              !args = MultiStack $ go (LastStackNonEmpty e) done
           in returnCekGo ctx (VConstr i args)
    -- s , case _ (C0 ... CN, ρ) ◅ constr i V1 .. Vm  ↦  s , [_ V1 ... Vm] ; ρ ▻ Ci
    returnStep computeCekGo _ _ _ (FrameCases env (Array cs) ctx) e = case e of
      VConstr i args -> case indexWord64_Array# cs i of
        Just t -> case args of
          EmptyStack -> computeCekGo ctx env t
          MultiStack rest -> computeCekGo (FrameAwaitFunValueN rest ctx) env t
        Nothing -> throwErrorWithValue (StructuralError $ MissingCaseBranchMachineError i) e
      -- Proceed with caser when expression given is not Constr.
      VCon val -> case unCaserBuiltin ?cekCaserBuiltin val cs of
        HeadError err -> throwErrorWithValue (OperationalError $ CekCaseBuiltinError err) e
        HeadOnly fX -> computeCekGo ctx env fX
        HeadSpine f xs -> computeCekGo (FrameAwaitFunConN xs ctx) env f
      _ -> throwErrorWithValue (StructuralError NonConstrScrutinizedMachineError) e
    {-# INLINE returnStep #-}

    forceStep
      :: CekCompute uni fun ann s
      -> CekReturn uni fun ann s
      -> ( Context uni fun ann
           -> fun
           -> ExBudgetStream
           -> BuiltinResult (CekValue uni fun ann)
           -> CekM uni fun s (DischargeResult uni fun)
         )
      -> CekReturn uni fun ann s
    forceStep computeGo _ _ !ctx (VDelay body env) = computeGo ctx env body
    forceStep _ returnGo resultGo !ctx builtin@(VBuiltin fun term runtime) = do
      let term' = Force () term
      case runtime of
        BuiltinExpectForce runtime' ->
          builtinStep returnGo (resultGo ctx fun) ctx fun term' runtime'
        _ ->
          throwErrorWithValue (StructuralError BuiltinTermArgumentExpectedMachineError) builtin
    forceStep _ _ _ !_ val =
      throwErrorWithValue (StructuralError NonPolymorphicInstantiationMachineError) val
    {-# INLINE forceStep #-}

    applyStep
      :: ( Context uni fun ann
           -> NTerm uni fun ann
           -> CekValEnv uni fun ann
           -> CekValue uni fun ann
           -> CekM uni fun s (DischargeResult uni fun)
         )
      -> CekReturn uni fun ann s
      -> ( Context uni fun ann
           -> fun
           -> ExBudgetStream
           -> BuiltinResult (CekValue uni fun ann)
           -> CekM uni fun s (DischargeResult uni fun)
         )
      -> CekApply uni fun ann s
    -- The pattern guard is explained in Note [Forcing CEK values before pattern matching].
    applyStep enterGo _ _ !ctx fun !arg
      | VLamAbs _ body env <- fun =
          enterGo ctx body env arg
    applyStep _ returnGo resultGo !ctx builtin@(VBuiltin fun funTerm runtime) arg = do
      let argTerm = dischargeResultToTerm $ dischargeCekValue arg
          term' = Apply () funTerm argTerm
      case runtime of
        BuiltinExpectArgument f ->
          builtinStep returnGo (resultGo ctx fun) ctx fun term' $ f arg
        _ ->
          throwErrorWithValue (StructuralError UnexpectedBuiltinTermArgumentMachineError) builtin
    applyStep _ _ _ !_ val _ =
      throwErrorWithValue (StructuralError NonFunctionalApplicationMachineError) val
    {-# INLINE applyStep #-}

    builtinStep
      :: CekReturn uni fun ann s
      -> ( ExBudgetStream
           -> BuiltinResult (CekValue uni fun ann)
           -> CekM uni fun s (DischargeResult uni fun)
         )
      -> CekBuiltin uni fun ann s
    builtinStep returnGo resultGo !ctx !fun term runtime = case runtime of
      BuiltinCostedResult budgets result -> resultGo budgets result
      _ -> returnGo ctx (VBuiltin fun term runtime)
    {-# INLINE builtinStep #-}

    builtinResultStep
      :: Context uni fun ann
      -> fun
      -> ExBudgetStream
      -> BuiltinResult (CekValue uni fun ann)
      -> CekM uni fun s (DischargeResult uni fun)
    builtinResultStep !ctx !fun !budgets0 getFXs = do
      let exCat = BBuiltinApp fun
          spendBudgets (ExBudgetLast budget) = spendBudget exCat budget
          spendBudgets (ExBudgetCons budget budgets) =
            spendBudget exCat budget *> spendBudgets budgets
      spendBudgets budgets0
      builtinResultRec ctx fun getFXs
    {-# INLINE builtinResultStep #-}

    builtinResultRec
      :: Context uni fun ann
      -> fun
      -> BuiltinResult (CekValue uni fun ann)
      -> CekM uni fun s (DischargeResult uni fun)
    -- See Note [CEK builtin result boundary].
    builtinResultRec !ctx !fun getFXs = case getFXs of
      BuiltinSuccess y -> returnCekRec ctx y
      BuiltinSuccessWithLogs logs y -> do
        ?cekEmitter logs
        returnCekRec ctx y
      BuiltinFailure logs err -> do
        ?cekEmitter logs
        throwBuiltinErrorWithCause (Builtin () fun) err
    {-# NOINLINE builtinResultRec #-}

    -- Spend the budget accumulated for a number of machine steps.
    spendAccumulatedBudget :: CekM uni fun s ()
    spendAccumulatedBudget = do
      let ctr = ?cekStepCounter
      iforCounter_ ctr spend
      resetCounter ctr
    -- Inlining this definition caused performance to degrade by 16+%:
    -- https://github.com/IntersectMBO/plutus/pull/5931
    {-# NOINLINE spendAccumulatedBudget #-}

    -- The total counter is not charged separately.
    -- See Note [Structure of the step counter]
    -- See Note [Spending accumulated budgets].
    spend !i !w =
      unless (i == (fromIntegral $ natVal $ Proxy @TotalCountIndex)) $
        let kind = toEnum i
         in spendBudget (BStep kind) (scaleBudget w (cekStepCost ?cekCosts kind))
    {-# INLINE [0] spend #-}

    -- See Note [Spending accumulated budgets].
    scaleBudget :: Word8 -> ExBudget -> ExBudget
    scaleBudget !w !budget = stimes w budget
    {-# NOINLINE scaleBudget #-}

    -- Accumulate a step and spend the accumulated budget when the slippage is reached.
    stepAndMaybeSpend :: StepKind -> CekM uni fun s ()
    stepAndMaybeSpend !kind = do
      -- See Note [Structure of the step counter]
      -- This generates let-expressions in GHC Core, however all of them bind unboxed things and
      -- so they don't survive further compilation, see https://stackoverflow.com/a/14090277
      let !counterIndex = fromEnum kind
          ctr = ?cekStepCounter
          !totalStepIndex = fromIntegral $ natVal (Proxy @TotalCountIndex)
      !unbudgetedStepsTotal <- modifyCounter totalStepIndex (+ 1) ctr
      _ <- modifyCounter counterIndex (+ 1) ctr
      -- There's no risk of overflow here, since we only ever increment the total
      -- steps by 1 and then check this condition.
      when (unbudgetedStepsTotal >= ?cekSlippage) spendAccumulatedBudget
    {-# INLINE stepAndMaybeSpend #-}

    spendBudget :: ExBudgetCategory fun -> ExBudget -> CekM uni fun s ()
    spendBudget = unCekBudgetSpender ?cekBudgetSpender
    {-# INLINE spendBudget #-}

    -- Look up a variable name in the environment.
    lookupVarName
      :: NamedDeBruijn
      -> CekValEnv uni fun ann
      -> CekM uni fun s (CekValue uni fun ann)
    lookupVarName varName@(NamedDeBruijn _ varIx) varEnv =
      Env.contIndexOne
        ( \case
            Nothing ->
              throwErrorWithCause (StructuralError OpenTermEvaluatedMachineError) $ Var () varName
            Just val -> pure val
        )
        varEnv
        (coerce varIx)
    {-# INLINE lookupVarName #-}
-- Wait until phase 1 to inline the loop so GHC can inline runCekM and initBudgeting first.
-- Then GHC can inline the restricting mode's spend function where the loop calls it.
{-# INLINE [1] enterComputeCek #-}

-- The type of the machine (runner function).
type MachineRunner cost uni fun ann =
  MachineParameters CekMachineCosts fun (CekValue uni fun ann)
  -> ExBudgetMode cost uni fun
  -> EmitterMode uni fun
  -> NTerm uni fun ann
  -> CekReport cost NamedDeBruijn uni fun

{-| Specialize the CEK machine at a budgeting mode and universe.
We include @fun@ so callers only need a single 'RunCek' constraint. Leave @fun@ polymorphic
in the restricting instance so the costing benchmarks and the ledger use the same CEK loop.
An empty instance uses the shared generic evaluator.
See Note [Passing specialized functions in class dictionaries]. -}
class InitBudgeting cost uni fun => RunCek cost uni fun where
  -- | Evaluate a de Bruijn term and report the result, final budget state and logs.
  runCekDeBruijn :: MachineRunner cost uni fun ann
  runCekDeBruijn = GHC.noinline runCekDeBruijnInline

-- See Note [Compilation peculiarities].
runCekDeBruijnInline :: InitBudgeting cost uni fun => MachineRunner cost uni fun ann
runCekDeBruijnInline params mode emitMode term =
  runCekM params mode emitMode $ do
    unCekBudgetSpender ?cekBudgetSpender BStartup $ runIdentity $ cekStartupCost ?cekCosts
    enterComputeCek NoFrame Env.empty term
{-# INLINE runCekDeBruijnInline #-}

{- Note [Accumulators for terms]
At a couple of points in the CEK machine (notably building the arguments to a constructor value)
we need to compute a list of terms into values.

Our usual strategy is to make a frame which has an (implicit) "hole" for the value we are computing,
and which stores the other sub-parts of the term as terms or values depending on whether we've computed
them yet or not (see e.g. how applications work).

We want to do the same sort of strategy here, but it's a bit more complicated. We need a hole
"in the middle" of the list, with computed values on one side and yet-to-be-computed terms on the other.
We also very much want to avoid allocating as much as possible.

The basic structure that we end up with has three parts:
1. Use the list of sub-terms from the original term as our "todo" queue, a list is a good structure for this.
2. Use an accumulator type with fast snoc to accumulate the values as we compute them.
3. Convert the accumulator quickly into a final type that is fast to process/lookup in later.

(this process was at one point made explicit with an interface, but in the end we just inlined it all away)

We tried at least three variants of this:
1. List/MutableVector/Vector
2. List/Seq/Seq
3. List/DList/List

Suprisingly, option 3 was just as performant as the others, so we opted to go with it for simplicity.
But there may well be a faster version.
-}
