-- editorconfig-checker-disable-file
{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE DeriveAnyClass #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE NumericUnderscores #-}
{-# LANGUAGE StrictData #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}

module PlutusCore.Evaluation.Machine.CostingFun.Core
  ( CostingFun (..)
  , CostModelFormula (..)
  , interpretTwoArgumentModel
  , budgetOneArgument
  , budgetTwoArguments
  , budgetThreeArguments
  , budgetFourArguments
  , budgetFiveArguments
  , budgetSixArguments
  , UnimplementedCostingFun (..)
  , Intercept (..)
  , Slope (..)
  , Coefficient0 (..)
  , Coefficient1 (..)
  , Coefficient2 (..)
  , Coefficient00 (..)
  , Coefficient10 (..)
  , Coefficient01 (..)
  , Coefficient20 (..)
  , Coefficient11 (..)
  , Coefficient02 (..)
  , Coefficient12 (..)
  , OneVariableLinearFunction (..)
  , OneVariableQuadraticFunction (..)
  , TwoVariableLinearFunction (..)
  , TwoVariableQuadraticFunction (..)
  , TwoVariableWithInteractionFunction (..)
  , ExpModCostingFunction (..)
  , ModelSubtractedSizes (..)
  , ModelConstantOrLinear (..) -- Deprecated: see below.
  , ModelConstantOrOneArgument (..)
  , ModelConstantOrTwoArguments (..)
  , ModelOneArgument (..)
  , ModelTwoArguments (..)
  , ModelThreeArguments (..)
  , ModelFourArguments (..)
  , ModelFiveArguments (..)
  , ModelSixArguments (..)
  , runCostingFunOneArgument
  , runCostingFunTwoArguments
  , runCostingFunThreeArguments
  , runCostingFunFourArguments
  , runCostingFunFiveArguments
  , runCostingFunSixArguments
  , Hashable
  )
where

import PlutusCore.Evaluation.Machine.CostStream
import PlutusCore.Evaluation.Machine.ExBudgetStream
import PlutusCore.Evaluation.Machine.ExMemory
import PlutusCore.Evaluation.Machine.ExMemoryUsage

import Control.DeepSeq
import Data.Default.Class
import Data.Hashable
import GHC.Exts
import GHC.Generics (Generic)
import Language.Haskell.TH.Syntax hiding
  ( Name
  , newName
  )

-- | A class used for convenience in this module, don't export it.
class OnMemoryUsages c a where
  {-| Turn

  > \mem1 ... memN -> f mem1 ... memN

  into

  > \arg1 ... argN -> f (memoryUsage arg1) ... (memoryUsage argN)

  so that we don't need to repeat those 'memoryUsage' calls at every use site, which would also
  require binding @arg*@ explicitly, i.e. require even more boilerplate. -}
  onMemoryUsages :: c -> a

instance
  (ab ~ (a -> b), ExMemoryUsage a, OnMemoryUsages c b)
  => OnMemoryUsages (CostStream -> c) ab
  where
  -- 'inline' is for making sure that 'memoryUsage' does get inlined.
  onMemoryUsages f = onMemoryUsages . f . flattenCostRose . inline memoryUsage
  {-# INLINE onMemoryUsages #-}

instance ab ~ ExBudgetStream => OnMemoryUsages ExBudgetStream ab where
  onMemoryUsages = id
  {-# INLINE onMemoryUsages #-}

{-| A type of costing functions parametric over a model type.  In practice the we
have one model type `Model<N>Arguments` for every N, where N is the arity of the
builtin whose costs we want to model.  Each model type has a number of
constructors defining different "shapes" of N-parameter functions which
calculate a cost given the sizes of the builtin's arguments. -}
data CostingFun model = CostingFun
  { costingFunCpu :: model
  , costingFunMemory :: model
  }
  deriving stock (Show, Eq, Generic, Lift, Functor)
  deriving anyclass (Default, NFData)

{-| In the initial stages of implementing a new builtin it is necessary to
   provide a temporary costing function which is used until the builtin has been
   properly costed: `see CostModelGeneration.md`.  Each `Model<N>Arguments` type
   defines an instance of this class where `unimplementedCostingFun` is a
   constant costing function which returns a very high cost for all inputs.
   This prevents new functions from being used in situations where costs are
   important until a sensible costing function has been implemented. -}
class UnimplementedCostingFun a where
  unimplementedCostingFun :: b -> CostingFun a

{-| Make a very expensive pair of CPU and memory costing functions.  The name is
   slightly misleading because it actually makes a function which returns such a
   pair, which is what is required at the use site in `PlutusCore.Default.Builtins`,
   where properly implemented costing functions are constructed from a
   BuiltinCostModel object.  We can't use maxBound :: CostingInteger because then the
   evaluator always fails; instead we assign a cost of 100,000,000,000, which is well
   beyond the current on-chain CPU and memory limits (10,000,000,000 and 14,000,000
   respectively) but still allows over 92,000,000 evaluations before the maximum
   CostingInteger is reached.  This allows us to use an "uncosted" builtin for
   testing and for running costing benchmarks, but will prevent it from being used
   when the Plutus Core evaluator is invoked by the ledger. -}
makeUnimplementedCostingFun :: (CostingInteger -> model) -> b -> CostingFun model
makeUnimplementedCostingFun c =
  const $ CostingFun (c k) (c k)
  where
    k = 100_000_000_000

{-| A model describes a cost as a function of the argument size streams.
The generic API selects the formula once when the runtime is built. The
variant templates apply the inline interpreter to a known constructor. -}
class CostModelFormula model where
  type Formula model
  dynamicFormula :: model -> Formula model
  staticFormula :: model -> Formula model

---------------- Types for use within costing functions ----------------

-- | A wrapped 'CostingInteger' that is supposed to be used as an intercept.
newtype Intercept = Intercept
  { unIntercept :: CostingInteger
  }
  deriving stock (Generic, Lift)
  deriving newtype (Show, Eq, Num, NFData)

-- | A wrapped 'CostingInteger' that is supposed to be used as a slope.
newtype Slope = Slope
  { unSlope :: CostingInteger
  }
  deriving stock (Generic, Lift)
  deriving newtype (Show, Eq, Num, NFData)

{-| A wrapped 'CostingInteger' that is supposed to be used as the degree 0
coefficient of a polynomial. -}
newtype Coefficient0 = Coefficient0
  { unCoefficient0 :: CostingInteger
  }
  deriving stock (Generic, Lift)
  deriving newtype (Show, Eq, Num, NFData)

{-| A wrapped 'CostingInteger' that is supposed to be used as the degree 1
coefficient of a polynomial. -}
newtype Coefficient1 = Coefficient1
  { unCoefficient1 :: CostingInteger
  }
  deriving stock (Generic, Lift)
  deriving newtype (Show, Eq, Num, NFData)

{-| A wrapped 'CostingInteger' that is supposed to be used as the degree 2
coefficient of a polynomial. -}
newtype Coefficient2 = Coefficient2
  { unCoefficient2 :: CostingInteger
  }
  deriving stock (Generic, Lift)
  deriving newtype (Show, Eq, Num, NFData)

{-| A wrapped 'CostingInteger' that is supposed to be used as the degree (0,0)
coefficient of a two-variable polynomial. -}
newtype Coefficient00 = Coefficient00
  { unCoefficient00 :: CostingInteger
  }
  deriving stock (Generic, Lift)
  deriving newtype (Show, Eq, Num, NFData)

{-| A wrapped 'CostingInteger' that is supposed to be used as the degree (1,0)
coefficient of a two-variable polynomial. -}
newtype Coefficient10 = Coefficient10
  { unCoefficient10 :: CostingInteger
  }
  deriving stock (Generic, Lift)
  deriving newtype (Show, Eq, Num, NFData)

{-| A wrapped 'CostingInteger' that is supposed to be used as the degree (0,1)
coefficient of a two-variable polynomial. -}
newtype Coefficient01 = Coefficient01
  { unCoefficient01 :: CostingInteger
  }
  deriving stock (Generic, Lift)
  deriving newtype (Show, Eq, Num, NFData)

{-| A wrapped 'CostingInteger' that is supposed to be used as the degree (2,0)
coefficient of a two-variable polynomial. -}
newtype Coefficient20 = Coefficient20
  { unCoefficient20 :: CostingInteger
  }
  deriving stock (Generic, Lift)
  deriving newtype (Show, Eq, Num, NFData)

{-| A wrapped 'CostingInteger' that is supposed to be used as the degree (1,1)
coefficient of a two-variable polynomial. -}
newtype Coefficient11 = Coefficient11
  { unCoefficient11 :: CostingInteger
  }
  deriving stock (Generic, Lift)
  deriving newtype (Show, Eq, Num, NFData)

{-| A wrapped 'CostingInteger' that is supposed to be used as the degree (0,2)
coefficient of a two-variable polynomial. -}
newtype Coefficient02 = Coefficient02
  { unCoefficient02 :: CostingInteger
  }
  deriving stock (Generic, Lift)
  deriving newtype (Show, Eq, Num, NFData)

{-| A wrapped 'CostingInteger' that is supposed to be used as the degree (1,2)
coefficient of a two-variable polynomial. -}
newtype Coefficient12 = Coefficient12
  { unCoefficient12 :: CostingInteger
  }
  deriving stock (Generic, Lift)
  deriving newtype (Show, Eq, Num, NFData)

---------------- One-argument costing functions ----------------

data ModelOneArgument
  = ModelOneArgumentConstantCost CostingInteger
  | ModelOneArgumentLinearInX OneVariableLinearFunction
  | ModelOneArgumentQuadraticInX OneVariableQuadraticFunction
  deriving stock (Show, Eq, Generic, Lift)
  deriving anyclass (NFData)

instance Default ModelOneArgument where
  def = ModelOneArgumentConstantCost maxBound

instance UnimplementedCostingFun ModelOneArgument where
  unimplementedCostingFun = makeUnimplementedCostingFun ModelOneArgumentConstantCost

{- Note [runCostingFun* API]
Costing functions take unlifted values, compute the 'ExMemory' of each of them and then invoke
the corresponding @run*Model@ over the computed 'ExMemory's. The reason why we don't just make the
costing functions take 'ExMemory's in the first place is that this would move the burden of
computing the 'ExMemory's onto the caller, i.e. the user defining the meaning of a builtin and it
would be just another hoop to jump through and a completely unnecessary complication for the user.

The reason why costing functions take unlifted values are:

1. we need to unlift them anyway to compute the result of a builtin application, so since we already
   need them elsewhere, we can utilize them in the costing machinery too. Otherwise the costing
   machinery would need to do some unlifting itself, which would be wasteful
2. the costing function might actually depend on the constants that get fed to the builtin.
   For example, checking equality of integers stored in a 'Data' object potentially has a different
   complexity to checking equality of lists of bytestrings
-}

{- Note [Optimizations of runCostingFun*]
We optimize all @runCostingFun*@ functions in the same way:

1. the two calls to @run*Model@ are placed right after matching on the first argument, so that
   they are partially computed and cached, which results in them being called only once per builtin
2. the CPU and memory fields of CostingFun are strict. Mapping dynamicFormula over them
   evaluates both partially applied functions before the budget function consumes its arguments
3. the whole definition is marked with @INLINE@, because it gets worker-wrapper transformed and we
   don't want to keep the worker separate from the wrapper as it just results in unnecessary
   wrapping-unwrapping

In order for @run*Model@ functions to be able to partially compute we need to define them
accordingly, i.e. by matching on the first argument and returning a lambda. We wrap one of the
clauses with a call to 'lazy', so that GHC does not "optimize" the function by moving matching to
the inside of the resulting lambda (which would defeat the whole purpose of caching the function).
It's enough to put 'lazy' in only one of the clauses for all of them to be compiled the right way,
however adding 'lazy' to all the other clauses too turned out to improve performance by a couple of
percent, reasons are unclear.

Alternatively, we could use @-fpedantic-bottoms@, which prevents GHC from moving matching above
a lambda (see https://github.com/IntersectMBO/plutus/pull/4621), however it doesn't make anything
faster, generates more Core and doesn't take much to break, hence we choose the hacky 'lazy'
version.

Since we want @run*Model@ functions to partially compute, we mark them as @OPAQUE@ to prevent GHC
from inlining them and breaking the sharing friendliness. Without the @OPAQUE@ Core doesn't seem
to be worse, however it was verified that no @OPAQUE@ causes a slowdown in both the @validation@
and @nofib@ benchmarks.

Note that looking at the generated Core isn't really enough. We might have enemies down the pipeline,
for example @-fstg-lift-lams@ looks suspicious:

> Enables the late lambda lifting optimisation on the STG intermediate language. This selectively
> lifts local functions to top-level by converting free variables into function parameters.

This wasn't investigated.

The static templates supply 'id' instead of 'lazy' to the same interpreter.
GHC can then beta-reduce the selected CPU and memory formulas inside the builtin.
The budget functions take those formulas directly.

These optimizations gave us a ~3.2% speedup at the time this Note was written.
-}

-- See Note [runCostingFun* API].
runCostingFunOneArgument
  :: ExMemoryUsage a1
  => CostingFun ModelOneArgument
  -> a1
  -> ExBudgetStream
runCostingFunOneArgument = budgetOneArgument . fmap dynamicFormula
{-# INLINE runCostingFunOneArgument #-}

budgetOneArgument
  :: ExMemoryUsage a1
  => CostingFun (Formula ModelOneArgument)
  -> a1
  -> ExBudgetStream
budgetOneArgument (CostingFun runCpu runMem) =
  onMemoryUsages $ \mem1 ->
    zipCostStream
      (runCpu mem1)
      (runMem mem1)
{-# INLINE budgetOneArgument #-}

{-| Take an intercept, a slope and a stream and scale each element of the stream by the slope and
cons the intercept to the stream afterwards. -}
scaleLinearly :: Intercept -> Slope -> CostStream -> CostStream
scaleLinearly (Intercept intercept) (Slope slope) =
  addCostStream (CostLast intercept) . mapCostStream (slope *)
{-# INLINE scaleLinearly #-}

{-| Evaluate the polynomial f(x) = ax^2+bx+c on a cost stream.  The lazy
strategy used here is based on the fact that

  f(r+x) = a(r+x)^2 + b(r+x) + c
         = ar^2 + 2axr + ax^2 + br + bx + c
         = f(r) + 2axr + ax^2 + bx

The name `scaleQuadratically` is perhaps a bit misleading, but it's not clear
what would be better. -}
scaleQuadratically
  :: OneVariableQuadraticFunction
  -> CostStream
  -> CostStream
scaleQuadratically (OneVariableQuadraticFunction (Coefficient0 c) (Coefficient1 b) (Coefficient2 a)) =
  addCostStream (CostLast c) . go 0
  where
    go :: CostingInteger -> CostStream -> CostStream
    go !r = \case
      -- r is the running total
      CostLast cost -> CostLast (f cost)
      CostCons cost costs -> CostCons (f cost) (go (r + cost) costs)
      where
        f :: CostingInteger -> CostingInteger
        f x = 2 * a * x * r + a * x * x + b * x
{-# INLINE scaleQuadratically #-}

instance CostModelFormula ModelOneArgument where
  type Formula ModelOneArgument = CostStream -> CostStream
  dynamicFormula = runOneArgumentModel
  {-# INLINE dynamicFormula #-}
  staticFormula = interpretOneArgumentModel id
  {-# INLINE staticFormula #-}

runOneArgumentModel
  :: ModelOneArgument
  -> CostStream
  -> CostStream
runOneArgumentModel = interpretOneArgumentModel lazy
{-# OPAQUE runOneArgumentModel #-}

interpretOneArgumentModel
  :: (Formula ModelOneArgument -> Formula ModelOneArgument)
  -> ModelOneArgument
  -> Formula ModelOneArgument
interpretOneArgumentModel cache = \case
  ModelOneArgumentConstantCost c ->
    cache $ \_ -> CostLast c
  ModelOneArgumentLinearInX (OneVariableLinearFunction intercept slope) ->
    cache $ \costs1 -> scaleLinearly intercept slope costs1
  ModelOneArgumentQuadraticInX f ->
    cache $ \costs1 -> scaleQuadratically f costs1
{-# INLINE interpretOneArgumentModel #-}

---------------- Two-argument costing functions ----------------

{- Because of the way the costing code has evolved the names of the model types
below aren't very consistent.  However it's a little difficult to change them
because that would change some of the JSON tags in the cost model file.  The
basic models are one-variable and two-variable linear models and their names
(`OneVariableLinearFunction` and `TwoVariableLinearFunction`) reflect this .
Other models have names like `ModelAddedSizes` and it might be more logical if
they were called things like `LinearInXPlusY` and so on since these are really
abstract functions that don't know anything about sizes.  Also many of the types
have their own intercept and slope values because they are linear on some
function of the inputs or are linear in some region of the plane.  Maybe these
should contain nested objects of type ModelLinearInOneVariable instead, but that
would complicate the JSON encoding and might also impact efficiency.
-}

-- | s * x + I
data OneVariableLinearFunction = OneVariableLinearFunction
  { oneVariableLinearFunctionIntercept :: Intercept
  , oneVariableLinearFunctionSlope :: Slope
  }
  deriving stock (Show, Eq, Generic, Lift)
  deriving anyclass (NFData)

-- | s1 * x + s2 * y + I
data TwoVariableLinearFunction = TwoVariableLinearFunction
  { twoVariableLinearFunctionIntercept :: Intercept
  , twoVariableLinearFunctionSlope1 :: Slope
  , twoVariableLinearFunctionSlope2 :: Slope
  }
  deriving stock (Show, Eq, Generic, Lift)
  deriving anyclass (NFData)

-- | c0 + c1*x + c2*x^2
data OneVariableQuadraticFunction = OneVariableQuadraticFunction
  { oneVariableQuadraticFunctionC0 :: Coefficient0
  , oneVariableQuadraticFunctionC1 :: Coefficient1
  , oneVariableQuadraticFunctionC2 :: Coefficient2
  }
  deriving stock (Show, Eq, Generic, Lift)
  deriving anyclass (NFData)

{- Note [Minimum values for two-variable quadratic costing functions] Unlike most
   of our other costing functions our use cases for two-variable quadratic
   costing functions may require one or more negative coefficients, so there's a
   danger that we could return a negative cost.  This is unlikely, but we make
   certain that it never happens by returning a result that is at never smaller
   than a minimum value that is stored along with the coefficients of the
   function.
-}
-- | c00 + c10*x + c01*y + c20*x^2 + c11*c*y + c02*y^2
data TwoVariableQuadraticFunction = TwoVariableQuadraticFunction
  { twoVariableQuadraticFunctionMinimum :: CostingInteger
  , twoVariableQuadraticFunctionC00 :: Coefficient00
  , twoVariableQuadraticFunctionC10 :: Coefficient10
  , twoVariableQuadraticFunctionC01 :: Coefficient01
  , twoVariableQuadraticFunctionC20 :: Coefficient20
  , twoVariableQuadraticFunctionC11 :: Coefficient11
  , twoVariableQuadraticFunctionC02 :: Coefficient02
  }
  deriving stock (Show, Eq, Generic, Lift)
  deriving anyclass (NFData)

evaluateTwoVariableQuadraticFunction
  :: TwoVariableQuadraticFunction
  -> CostingInteger
  -> CostingInteger
  -> CostingInteger
evaluateTwoVariableQuadraticFunction
  ( TwoVariableQuadraticFunction
      minVal
      (Coefficient00 c00)
      (Coefficient10 c10)
      (Coefficient01 c01)
      (Coefficient20 c20)
      (Coefficient11 c11)
      (Coefficient02 c02)
    )
  x
  y = max minVal (c00 + c10 * x + c01 * y + c20 * x * x + c11 * x * y + c02 * y * y)
-- We want to be absolutely sure that we don't get back a negative number
-- here: see Note [Minimum values for two-variable quadratic costing functions]
{-# INLINE evaluateTwoVariableQuadraticFunction #-}

{-| c00 + c01x*y + c12x*y^2
This is used only for `expModInteger`, whose costing is quite complex. -}
data ExpModCostingFunction = ExpModCostingFunction
  { coefficient00 :: Coefficient00
  , coefficient11 :: Coefficient11
  , coefficient12 :: Coefficient12
  }
  deriving stock (Show, Eq, Generic, Lift)
  deriving anyclass (NFData)

{-| Calculate the cost of calling `expModInteger a e m` where a is of size aa, e
is of size ee, and m is of size mm.  If aa>mm then the cost is increased by
50% to impose a penalty for the extra cost of initially reducing `a` modulo `m`.
If large values of `a` really are required then the penalty can be avoided by
calling `modInteger` before `expModInteger`. -}
evaluateExpModCostingFunction
  :: ExpModCostingFunction
  -> CostingInteger
  -> CostingInteger
  -> CostingInteger
  -> CostingInteger
evaluateExpModCostingFunction
  ( ExpModCostingFunction
      (Coefficient00 c00)
      (Coefficient11 c11)
      (Coefficient12 c12)
    )
  aa
  ee
  mm =
    if aa <= mm
      then cost0
      else cost0 + (cost0 `dividedBy` 2)
    where
      cost0 = c00 + c11 * ee * mm + c12 * ee * mm * mm
{-# INLINE evaluateExpModCostingFunction #-}

-- | s * (x - y) + I

{- In principle we could use ModelConstantOrOneArgument here, but that would
change the order of the cost model parameters since the minimum value would come
first instead of last, so for the time being we use a special type. We may be
able to change this later if we move to a self-describing cost model format
where the cost model parameters include the type of the costing function. See
Note [Backward compatibility for costing functions]. -}
data ModelSubtractedSizes = ModelSubtractedSizes
  { modelSubtractedSizesIntercept :: Intercept
  , modelSubtractedSizesSlope :: Slope
  , modelSubtractedSizesMinimum :: CostingInteger
  }
  deriving stock (Show, Eq, Generic, Lift)
  deriving anyclass (NFData)

-- | if p then s*x else c; p depends on usage

{- NB: this is subsumed by ModelConstantOrOneArgument, but we have to keep it
-- for the time being.  See Note [Backward compatibility for costing functions]. -}
data ModelConstantOrLinear = ModelConstantOrLinear
  { modelConstantOrLinearConstant :: CostingInteger
  , modelConstantOrLinearIntercept :: Intercept
  , modelConstantOrLinearSlope :: Slope
  }
  deriving stock (Show, Eq, Generic, Lift)
  deriving anyclass (NFData)

-- | if p then f(x) else c; p depends on usage
data ModelConstantOrOneArgument = ModelConstantOrOneArgument
  { modelConstantOrOneArgumentConstant :: CostingInteger
  , modelConstantOrOneArgumentModel :: ModelOneArgument
  }
  deriving stock (Show, Eq, Generic, Lift)
  deriving anyclass (NFData)

-- | if p then f(x,y) else c; p depends on usage
data ModelConstantOrTwoArguments = ModelConstantOrTwoArguments
  { modelConstantOrTwoArgumentsConstant :: CostingInteger
  , modelConstantOrTwoArgumentsModel :: ModelTwoArguments
  }
  deriving stock (Show, Eq, Generic, Lift)
  deriving anyclass (NFData)

-- | c10*x + c01*y + c11*x*y + c00
data TwoVariableWithInteractionFunction = TwoVariableWithInteractionFunction
  { twoVariableWithInteractionFunctionC00 :: Coefficient00
  , twoVariableWithInteractionFunctionC10 :: Coefficient10
  , twoVariableWithInteractionFunctionC01 :: Coefficient01
  , twoVariableWithInteractionFunctionC11 :: Coefficient11
  }
  deriving stock (Show, Eq, Generic, Lift)
  deriving anyclass (NFData)

evaluateTwoVariableWithInteractionFunction
  :: TwoVariableWithInteractionFunction
  -> CostingInteger
  -> CostingInteger
  -> CostingInteger
evaluateTwoVariableWithInteractionFunction
  ( TwoVariableWithInteractionFunction
      (Coefficient00 c00)
      (Coefficient10 c10)
      (Coefficient01 c01)
      (Coefficient11 c11)
    )
  x
  y =
    c10 * x + c01 * y + c11 * (x * y) + c00

{- Note [Backward compatibility for costing functions].  The PR at
   https://github.com/IntersectMBO/plutus/pull/5857 generalised the costing
   function types and made them more composable: in particular,
   ModelTwoArgumentsLinearOnDiagonal was replaced by
   ModelTwoArgumentsConstOffDiagonal and ModelConstantOrLinear was removed.
   However, this changes some of the tags (specifically, for `equalsByteString`
   and `equalsString`) in builtinCostModel.json, and these are used in the
   Alonzo genesis file and so shouldn't be changed.  For the time being we've
   restored the ModelTwoArgumentsLinearOnDiagonal constructor so that we can
   still deal with the old tags.  New builtins should use
   ModelTwoArgumentsConstOffDiagonal instead.  A better long-term solution might
   be to adapt the JSON conversion code to translate linear_on_diagonal objects
   to ConstOffDiagonal objects (and perhaps back, although configurable cost
   models may mean that we don't need to do that).
-}

data ModelTwoArguments
  = ModelTwoArgumentsConstantCost CostingInteger
  | ModelTwoArgumentsLinearInX OneVariableLinearFunction
  | ModelTwoArgumentsLinearInY OneVariableLinearFunction
  | ModelTwoArgumentsLinearInY2 ModelSubtractedSizes
  | ModelTwoArgumentsLinearInXAndY TwoVariableLinearFunction
  | ModelTwoArgumentsAddedSizes OneVariableLinearFunction
  | ModelTwoArgumentsSubtractedSizes ModelSubtractedSizes
  | ModelTwoArgumentsMultipliedSizes OneVariableLinearFunction
  | ModelTwoArgumentsMinSize OneVariableLinearFunction
  | ModelTwoArgumentsMaxSize OneVariableLinearFunction
  | ModelTwoArgumentsLinearOnDiagonal ModelConstantOrLinear
  | ModelTwoArgumentsConstOffDiagonal ModelConstantOrOneArgument
  | ModelTwoArgumentsConstAboveDiagonal ModelConstantOrTwoArguments
  | ModelTwoArgumentsConstBelowDiagonal ModelConstantOrTwoArguments
  | ModelTwoArgumentsQuadraticInY OneVariableQuadraticFunction
  | ModelTwoArgumentsQuadraticInXAndY TwoVariableQuadraticFunction
  | ModelTwoArgumentsWithInteractionInXAndY TwoVariableWithInteractionFunction
  | ModelTwoArgumentsAboveAndBelowDiagonal ModelConstantOrTwoArguments
  deriving stock (Show, Eq, Generic, Lift)
  deriving anyclass (NFData)

instance Default ModelTwoArguments where
  def = ModelTwoArgumentsConstantCost maxBound

instance UnimplementedCostingFun ModelTwoArguments where
  unimplementedCostingFun = makeUnimplementedCostingFun ModelTwoArgumentsConstantCost

-- See Note [runCostingFun* API].
runCostingFunTwoArguments
  :: ( ExMemoryUsage a1
     , ExMemoryUsage a2
     )
  => CostingFun ModelTwoArguments
  -> a1
  -> a2
  -> ExBudgetStream
runCostingFunTwoArguments = budgetTwoArguments . fmap dynamicFormula
{-# INLINE runCostingFunTwoArguments #-}

budgetTwoArguments
  :: ( ExMemoryUsage a1
     , ExMemoryUsage a2
     )
  => CostingFun (Formula ModelTwoArguments)
  -> a1
  -> a2
  -> ExBudgetStream
budgetTwoArguments (CostingFun runCpu runMem) =
  onMemoryUsages $ \mem1 mem2 ->
    zipCostStream
      (runCpu mem1 mem2)
      (runMem mem1 mem2)
{-# INLINE budgetTwoArguments #-}

{-| Take an intercept, two slopes and two streams, and scale each element of
the first stream by the first slope, each element of the second stream by the
second slope, add the two scaled streams together, and cons the intercept to
the stream afterwards. -}
scaleLinearlyTwoVariables :: Intercept -> Slope -> CostStream -> Slope -> CostStream -> CostStream
scaleLinearlyTwoVariables (Intercept intercept) (Slope slope1) stream1 (Slope slope2) stream2 =
  addCostStream
    (CostLast intercept)
    ( addCostStream
        (mapCostStream (slope1 *) stream1)
        (mapCostStream (slope2 *) stream2)
    )
{-# INLINE scaleLinearlyTwoVariables #-}

instance CostModelFormula ModelTwoArguments where
  type Formula ModelTwoArguments = CostStream -> CostStream -> CostStream
  dynamicFormula = runTwoArgumentModel
  {-# INLINE dynamicFormula #-}
  staticFormula = interpretTwoArgumentModel id runTwoArgumentModel
  {-# INLINE staticFormula #-}

runTwoArgumentModel
  :: ModelTwoArguments
  -> CostStream
  -> CostStream
  -> CostStream
runTwoArgumentModel = interpretTwoArgumentModel lazy runTwoArgumentModel
{-# OPAQUE runTwoArgumentModel #-}

interpretTwoArgumentModel
  :: (Formula ModelTwoArguments -> Formula ModelTwoArguments)
  -> (ModelTwoArguments -> Formula ModelTwoArguments)
  -> ModelTwoArguments
  -> Formula ModelTwoArguments
interpretTwoArgumentModel cache nested = \case
  ModelTwoArgumentsConstantCost c -> cache $ \_ _ -> CostLast c
  ModelTwoArgumentsAddedSizes (OneVariableLinearFunction intercept slope) ->
    cache $ \costs1 costs2 ->
      scaleLinearly intercept slope $ addCostStream costs1 costs2
  ModelTwoArgumentsSubtractedSizes (ModelSubtractedSizes intercept slope minSize) ->
    cache $ \costs1 costs2 -> do
      let !size1 = sumCostStream costs1
          !size2 = sumCostStream costs2
      scaleLinearly intercept slope $ CostLast (max minSize $ size1 - size2)
  ModelTwoArgumentsMultipliedSizes (OneVariableLinearFunction intercept slope) ->
    cache $ \costs1 costs2 -> do
      let !size1 = sumCostStream costs1
          !size2 = sumCostStream costs2
      scaleLinearly intercept slope $ CostLast (size1 * size2)
  ModelTwoArgumentsMinSize (OneVariableLinearFunction intercept slope) ->
    cache $ \costs1 costs2 -> do
      scaleLinearly intercept slope $ minCostStream costs1 costs2
  ModelTwoArgumentsMaxSize (OneVariableLinearFunction intercept slope) ->
    cache $ \costs1 costs2 -> do
      let !size1 = sumCostStream costs1
          !size2 = sumCostStream costs2
      scaleLinearly intercept slope $ CostLast (max size1 size2)
  ModelTwoArgumentsLinearInX (OneVariableLinearFunction intercept slope) ->
    cache $ \costs1 _ ->
      scaleLinearly intercept slope costs1
  ModelTwoArgumentsLinearInY (OneVariableLinearFunction intercept slope) ->
    cache $ \_ costs2 ->
      scaleLinearly intercept slope costs2
  ModelTwoArgumentsLinearInY2 (ModelSubtractedSizes intercept slope _) ->
    cache $ \_ costs2 ->
      scaleLinearly intercept slope costs2
  ModelTwoArgumentsLinearInXAndY (TwoVariableLinearFunction intercept slope1 slope2) ->
    cache $ \costs1 costs2 ->
      scaleLinearlyTwoVariables intercept slope1 costs1 slope2 costs2
  -- See Note [Backward compatibility for costing functions]
  -- Off the diagonal, return the constant.  On the diagonal, run the one-variable linear model.
  ModelTwoArgumentsLinearOnDiagonal (ModelConstantOrLinear c intercept slope) ->
    cache $ \costs1 costs2 -> do
      let !size1 = sumCostStream costs1
          !size2 = sumCostStream costs2
      if size1 == size2
        then scaleLinearly intercept slope $ CostLast size1
        else CostLast c
  -- Off the diagonal, return the constant.  On the diagonal, run the other model.
  ModelTwoArgumentsConstOffDiagonal (ModelConstantOrOneArgument c m) ->
    case runOneArgumentModel m of
      !run -> cache $ \costs1 costs2 -> do
        let !size1 = sumCostStream costs1
            !size2 = sumCostStream costs2
        if size1 /= size2
          then CostLast c
          else run (CostLast size1)
  -- Below the diagonal, return the constant. Above the diagonal, run the other model.
  ModelTwoArgumentsConstBelowDiagonal (ModelConstantOrTwoArguments c m) ->
    case nested m of
      !run -> cache $ \costs1 costs2 -> do
        let !size1 = sumCostStream costs1
            !size2 = sumCostStream costs2
        if size1 > size2
          then CostLast c
          else run (CostLast size1) (CostLast size2)
  -- Above the diagonal, return the constant. Below the diagonal, run the other model.
  ModelTwoArgumentsConstAboveDiagonal (ModelConstantOrTwoArguments c m) ->
    case nested m of
      !run -> cache $ \costs1 costs2 -> do
        let !size1 = sumCostStream costs1
            !size2 = sumCostStream costs2
        if size1 < size2
          then CostLast c
          else run (CostLast size1) (CostLast size2)
  ModelTwoArgumentsAboveAndBelowDiagonal (ModelConstantOrTwoArguments _c m) ->
    case nested m of
      !run -> cache $ \costs1 costs2 -> do
        let !size1 = sumCostStream costs1
            !size2 = sumCostStream costs2
        run (CostLast (max size1 size2)) (CostLast (min size1 size2))
  ModelTwoArgumentsQuadraticInY f ->
    cache $ \_ costs2 -> scaleQuadratically f costs2
  ModelTwoArgumentsQuadraticInXAndY f ->
    cache $ \costs1 costs2 ->
      let !size1 = sumCostStream costs1
          !size2 = sumCostStream costs2
       in CostLast $ evaluateTwoVariableQuadraticFunction f size1 size2
  ModelTwoArgumentsWithInteractionInXAndY f ->
    cache $ \costs1 costs2 ->
      let !size1 = sumCostStream costs1
          !size2 = sumCostStream costs2
       in CostLast $ evaluateTwoVariableWithInteractionFunction f size1 size2
{-# INLINE interpretTwoArgumentModel #-}

---------------- Three-argument costing functions ----------------

data ModelThreeArguments
  = ModelThreeArgumentsConstantCost CostingInteger
  | ModelThreeArgumentsLinearInX OneVariableLinearFunction
  | ModelThreeArgumentsLinearInY OneVariableLinearFunction
  | ModelThreeArgumentsLinearInZ OneVariableLinearFunction
  | ModelThreeArgumentsQuadraticInZ OneVariableQuadraticFunction
  | ModelThreeArgumentsLiteralInYOrLinearInZ OneVariableLinearFunction
  | ModelThreeArgumentsLinearInMaxYZ OneVariableLinearFunction
  | ModelThreeArgumentsLinearInYAndZ TwoVariableLinearFunction
  | ModelThreeArgumentsQuadraticInYAndZ TwoVariableQuadraticFunction
  | ModelThreeArgumentsExpModCost ExpModCostingFunction
  deriving stock (Show, Eq, Generic, Lift)
  deriving anyclass (NFData)

instance Default ModelThreeArguments where
  def = ModelThreeArgumentsConstantCost maxBound

instance UnimplementedCostingFun ModelThreeArguments where
  unimplementedCostingFun = makeUnimplementedCostingFun ModelThreeArgumentsConstantCost

instance CostModelFormula ModelThreeArguments where
  type Formula ModelThreeArguments = CostStream -> CostStream -> CostStream -> CostStream
  dynamicFormula = runThreeArgumentModel
  {-# INLINE dynamicFormula #-}
  staticFormula = interpretThreeArgumentModel id
  {-# INLINE staticFormula #-}

runThreeArgumentModel
  :: ModelThreeArguments
  -> CostStream
  -> CostStream
  -> CostStream
  -> CostStream
runThreeArgumentModel = interpretThreeArgumentModel lazy
{-# OPAQUE runThreeArgumentModel #-}

interpretThreeArgumentModel
  :: (Formula ModelThreeArguments -> Formula ModelThreeArguments)
  -> ModelThreeArguments
  -> Formula ModelThreeArguments
interpretThreeArgumentModel cache = \case
  ModelThreeArgumentsConstantCost c -> cache $ \_ _ _ -> CostLast c
  ModelThreeArgumentsLinearInX (OneVariableLinearFunction intercept slope) ->
    cache $ \costs1 _ _ ->
      scaleLinearly intercept slope costs1
  ModelThreeArgumentsLinearInY (OneVariableLinearFunction intercept slope) ->
    cache $ \_ costs2 _ ->
      scaleLinearly intercept slope costs2
  ModelThreeArgumentsLinearInZ (OneVariableLinearFunction intercept slope) ->
    cache $ \_ _ costs3 ->
      scaleLinearly intercept slope costs3
  ModelThreeArgumentsQuadraticInZ f ->
    cache $ \_ _ costs3 -> scaleQuadratically f costs3
  {- Either a literal number of bytes or a linear function.  This is for
     `integerToByteString`, where if the second argument is zero, the output
     bytestring has the minimum length required to contain the converted integer,
     but if the second argument is nonzero it specifies the exact length of the
     output bytestring. We could generalise this to something like `LinearInYOrZ`
     since the argument wrapping takes care of calculating the memory usages for
     us anyway (the costing function here knows nothing about the wrapper: it just
     gets a number from `onMemoryUsages`).
  -}
  ModelThreeArgumentsLiteralInYOrLinearInZ (OneVariableLinearFunction intercept slope) ->
    cache $ \_ costs2 costs3 ->
      let !width = sumCostStream costs2
       in if width == 0
            then scaleLinearly intercept slope costs3
            else costs2
  ModelThreeArgumentsLinearInMaxYZ (OneVariableLinearFunction intercept slope) ->
    cache $ \_ costs2 costs3 ->
      let !size2 = sumCostStream costs2
          !size3 = sumCostStream costs3
       in scaleLinearly intercept slope $ CostLast (max size2 size3)
  ModelThreeArgumentsLinearInYAndZ (TwoVariableLinearFunction intercept slope2 slope3) ->
    cache $ \_costs1 costs2 costs3 ->
      scaleLinearlyTwoVariables intercept slope2 costs2 slope3 costs3
  ModelThreeArgumentsQuadraticInYAndZ f ->
    cache $ \_ costs2 costs3 ->
      let !size2 = sumCostStream costs2
          !size3 = sumCostStream costs3
       in CostLast $ evaluateTwoVariableQuadraticFunction f size2 size3
  ModelThreeArgumentsExpModCost f ->
    cache $ \costs1 costs2 costs3 ->
      let !size1 = sumCostStream costs1
          !size2 = sumCostStream costs2
          !size3 = sumCostStream costs3
       in CostLast $ evaluateExpModCostingFunction f size1 size2 size3
{-# INLINE interpretThreeArgumentModel #-}

-- See Note [runCostingFun* API].
runCostingFunThreeArguments
  :: ( ExMemoryUsage a1
     , ExMemoryUsage a2
     , ExMemoryUsage a3
     )
  => CostingFun ModelThreeArguments
  -> a1
  -> a2
  -> a3
  -> ExBudgetStream
runCostingFunThreeArguments = budgetThreeArguments . fmap dynamicFormula
{-# INLINE runCostingFunThreeArguments #-}

budgetThreeArguments
  :: ( ExMemoryUsage a1
     , ExMemoryUsage a2
     , ExMemoryUsage a3
     )
  => CostingFun (Formula ModelThreeArguments)
  -> a1
  -> a2
  -> a3
  -> ExBudgetStream
budgetThreeArguments (CostingFun runCpu runMem) =
  onMemoryUsages $ \mem1 mem2 mem3 ->
    zipCostStream
      (runCpu mem1 mem2 mem3)
      (runMem mem1 mem2 mem3)
{-# INLINE budgetThreeArguments #-}

---------------- Four-argument costing functions ----------------

data ModelFourArguments
  = ModelFourArgumentsConstantCost CostingInteger
  | ModelFourArgumentsLinearInU OneVariableLinearFunction
  deriving stock (Show, Eq, Generic, Lift)
  deriving anyclass (NFData)

instance Default ModelFourArguments where
  def = ModelFourArgumentsConstantCost maxBound

instance UnimplementedCostingFun ModelFourArguments where
  unimplementedCostingFun = makeUnimplementedCostingFun ModelFourArgumentsConstantCost

instance CostModelFormula ModelFourArguments where
  type Formula ModelFourArguments = CostStream -> CostStream -> CostStream -> CostStream -> CostStream
  dynamicFormula = runFourArgumentModel
  {-# INLINE dynamicFormula #-}
  staticFormula = interpretFourArgumentModel id
  {-# INLINE staticFormula #-}

runFourArgumentModel
  :: ModelFourArguments
  -> CostStream
  -> CostStream
  -> CostStream
  -> CostStream
  -> CostStream
runFourArgumentModel = interpretFourArgumentModel lazy
{-# OPAQUE runFourArgumentModel #-}

interpretFourArgumentModel
  :: (Formula ModelFourArguments -> Formula ModelFourArguments)
  -> ModelFourArguments
  -> Formula ModelFourArguments
interpretFourArgumentModel cache = \case
  ModelFourArgumentsConstantCost c -> cache $ \_ _ _ _ -> CostLast c
  ModelFourArgumentsLinearInU (OneVariableLinearFunction intercept slope) ->
    cache $ \_ _ _ costs4 ->
      scaleLinearly intercept slope costs4
{-# INLINE interpretFourArgumentModel #-}

-- See Note [runCostingFun* API].
runCostingFunFourArguments
  :: ( ExMemoryUsage a1
     , ExMemoryUsage a2
     , ExMemoryUsage a3
     , ExMemoryUsage a4
     )
  => CostingFun ModelFourArguments
  -> a1
  -> a2
  -> a3
  -> a4
  -> ExBudgetStream
runCostingFunFourArguments = budgetFourArguments . fmap dynamicFormula
{-# INLINE runCostingFunFourArguments #-}

budgetFourArguments
  :: ( ExMemoryUsage a1
     , ExMemoryUsage a2
     , ExMemoryUsage a3
     , ExMemoryUsage a4
     )
  => CostingFun (Formula ModelFourArguments)
  -> a1
  -> a2
  -> a3
  -> a4
  -> ExBudgetStream
budgetFourArguments (CostingFun runCpu runMem) =
  onMemoryUsages $ \mem1 mem2 mem3 mem4 ->
    zipCostStream
      (runCpu mem1 mem2 mem3 mem4)
      (runMem mem1 mem2 mem3 mem4)
{-# INLINE budgetFourArguments #-}

---------------- Five-argument costing functions ----------------

data ModelFiveArguments
  = ModelFiveArgumentsConstantCost CostingInteger
  deriving stock (Show, Eq, Generic, Lift)
  deriving anyclass (NFData)

instance Default ModelFiveArguments where
  def = ModelFiveArgumentsConstantCost maxBound

instance UnimplementedCostingFun ModelFiveArguments where
  unimplementedCostingFun = makeUnimplementedCostingFun ModelFiveArgumentsConstantCost

instance CostModelFormula ModelFiveArguments where
  type
    Formula ModelFiveArguments =
      CostStream -> CostStream -> CostStream -> CostStream -> CostStream -> CostStream
  dynamicFormula = runFiveArgumentModel
  {-# INLINE dynamicFormula #-}
  staticFormula = interpretFiveArgumentModel id
  {-# INLINE staticFormula #-}

runFiveArgumentModel
  :: ModelFiveArguments
  -> CostStream
  -> CostStream
  -> CostStream
  -> CostStream
  -> CostStream
  -> CostStream
runFiveArgumentModel = interpretFiveArgumentModel lazy
{-# OPAQUE runFiveArgumentModel #-}

interpretFiveArgumentModel
  :: (Formula ModelFiveArguments -> Formula ModelFiveArguments)
  -> ModelFiveArguments
  -> Formula ModelFiveArguments
interpretFiveArgumentModel cache = \case
  ModelFiveArgumentsConstantCost c -> cache $ \_ _ _ _ _ -> CostLast c
{-# INLINE interpretFiveArgumentModel #-}

-- See Note [runCostingFun* API].
runCostingFunFiveArguments
  :: ( ExMemoryUsage a1
     , ExMemoryUsage a2
     , ExMemoryUsage a3
     , ExMemoryUsage a4
     , ExMemoryUsage a5
     )
  => CostingFun ModelFiveArguments
  -> a1
  -> a2
  -> a3
  -> a4
  -> a5
  -> ExBudgetStream
runCostingFunFiveArguments = budgetFiveArguments . fmap dynamicFormula
{-# INLINE runCostingFunFiveArguments #-}

budgetFiveArguments
  :: ( ExMemoryUsage a1
     , ExMemoryUsage a2
     , ExMemoryUsage a3
     , ExMemoryUsage a4
     , ExMemoryUsage a5
     )
  => CostingFun (Formula ModelFiveArguments)
  -> a1
  -> a2
  -> a3
  -> a4
  -> a5
  -> ExBudgetStream
budgetFiveArguments (CostingFun runCpu runMem) =
  onMemoryUsages $ \mem1 mem2 mem3 mem4 mem5 ->
    zipCostStream
      (runCpu mem1 mem2 mem3 mem4 mem5)
      (runMem mem1 mem2 mem3 mem4 mem5)
{-# INLINE budgetFiveArguments #-}

---------------- Six-argument costing functions ----------------

data ModelSixArguments
  = ModelSixArgumentsConstantCost CostingInteger
  deriving stock (Show, Eq, Generic, Lift)
  deriving anyclass (NFData)

instance Default ModelSixArguments where
  def = ModelSixArgumentsConstantCost maxBound

instance UnimplementedCostingFun ModelSixArguments where
  unimplementedCostingFun = makeUnimplementedCostingFun ModelSixArgumentsConstantCost

instance CostModelFormula ModelSixArguments where
  type
    Formula ModelSixArguments =
      CostStream -> CostStream -> CostStream -> CostStream -> CostStream -> CostStream -> CostStream
  dynamicFormula = runSixArgumentModel
  {-# INLINE dynamicFormula #-}
  staticFormula = interpretSixArgumentModel id
  {-# INLINE staticFormula #-}

runSixArgumentModel
  :: ModelSixArguments
  -> CostStream
  -> CostStream
  -> CostStream
  -> CostStream
  -> CostStream
  -> CostStream
  -> CostStream
runSixArgumentModel = interpretSixArgumentModel lazy
{-# OPAQUE runSixArgumentModel #-}

interpretSixArgumentModel
  :: (Formula ModelSixArguments -> Formula ModelSixArguments)
  -> ModelSixArguments
  -> Formula ModelSixArguments
interpretSixArgumentModel cache = \case
  ModelSixArgumentsConstantCost c -> cache $ \_ _ _ _ _ _ -> CostLast c
{-# INLINE interpretSixArgumentModel #-}

-- See Note [runCostingFun* API].
runCostingFunSixArguments
  :: ( ExMemoryUsage a1
     , ExMemoryUsage a2
     , ExMemoryUsage a3
     , ExMemoryUsage a4
     , ExMemoryUsage a5
     , ExMemoryUsage a6
     )
  => CostingFun ModelSixArguments
  -> a1
  -> a2
  -> a3
  -> a4
  -> a5
  -> a6
  -> ExBudgetStream
runCostingFunSixArguments = budgetSixArguments . fmap dynamicFormula
{-# INLINE runCostingFunSixArguments #-}

budgetSixArguments
  :: ( ExMemoryUsage a1
     , ExMemoryUsage a2
     , ExMemoryUsage a3
     , ExMemoryUsage a4
     , ExMemoryUsage a5
     , ExMemoryUsage a6
     )
  => CostingFun (Formula ModelSixArguments)
  -> a1
  -> a2
  -> a3
  -> a4
  -> a5
  -> a6
  -> ExBudgetStream
budgetSixArguments (CostingFun runCpu runMem) =
  onMemoryUsages $ \mem1 mem2 mem3 mem4 mem5 mem6 ->
    zipCostStream
      (runCpu mem1 mem2 mem3 mem4 mem5 mem6)
      (runMem mem1 mem2 mem3 mem4 mem5 mem6)
{-# INLINE budgetSixArguments #-}
