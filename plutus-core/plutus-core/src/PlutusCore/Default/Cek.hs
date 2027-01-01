{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE MonoLocalBinds #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE UndecidableInstances #-}
-- See Note [Optimizing the restricting CEK loop] and Note [CEK common-block elimination].
{-# OPTIONS_GHC -O2 -fno-cmm-elim-common-blocks -fspec-constr-count=9 #-}
{-# OPTIONS_GHC -Wno-orphans #-}

module PlutusCore.Default.Cek () where

import PlutusCore.Default (DefaultUni)
import UntypedPlutusCore.Evaluation.Machine.Cek.ExBudgetMode
import UntypedPlutusCore.Evaluation.Machine.Cek.Internal
  ( RunCek (runCekDeBruijn)
  , ThrowableBuiltins
  , runCekDeBruijnInline
  )

import GHC.Exts qualified as GHC (inline)

{- Note [Optimizing the restricting CEK loop]
The 'RestrictingSt' instance inlines 'runCekDeBruijnInline', so GHC optimizes the
restricting loop in this module. Counting and tallying use the shared generic loop
compiled in "UntypedPlutusCore.Evaluation.Machine.Cek.Internal".

At Cabal's default @-O1@, SpecConstr is disabled. We enable it with @-O2@ and raise
its limit to nine specializations to cover the contexts described in
Note [CEK transition continuations] in "UntypedPlutusCore.Evaluation.Machine.Cek.Internal".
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

-- See Note [Passing specialized functions in class dictionaries].
-- Specializing the term annotation to () gave no measurable benefit in the validation
-- benchmarks, so we keep it polymorphic.
instance ThrowableBuiltins DefaultUni fun => RunCek RestrictingSt DefaultUni fun where
  -- Eta-expand so GHC's worker/wrapper transformation can unpack the machine parameters
  -- and pass the initial CPU and memory budgets unboxed to the specialized worker.
  runCekDeBruijn params mode emit term = GHC.inline runCekDeBruijnInline params mode emit term
  {-# NOINLINE runCekDeBruijn #-}

instance ThrowableBuiltins DefaultUni fun => RunCek CountingSt DefaultUni fun
instance (ThrowableBuiltins DefaultUni fun, Hashable fun) => RunCek (TallyingSt fun) DefaultUni fun
