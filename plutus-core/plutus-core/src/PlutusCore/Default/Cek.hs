{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE MonoLocalBinds #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE UndecidableInstances #-}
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
