{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# OPTIONS_GHC -Wno-orphans #-}

module PlutusCore.Default.Cek () where

import PlutusCore.Default (DefaultFun, DefaultUni)
import UntypedPlutusCore.Evaluation.Machine.Cek.ExBudgetMode
import UntypedPlutusCore.Evaluation.Machine.Cek.Internal
  ( RunCek (runCekDeBruijn)
  , runCekDeBruijnInline
  )

import GHC.Exts qualified as GHC (inline)

-- See Note [Passing specialized functions in class dictionaries].
-- Specializing the term annotation to () gave no measurable benefit in the validation
-- benchmarks, so we keep it polymorphic.
instance RunCek RestrictingSt DefaultUni DefaultFun where
  -- Eta-expand so GHC's worker/wrapper transformation can unpack the machine parameters
  -- and pass the initial CPU and memory budgets unboxed to the specialized worker.
  runCekDeBruijn params mode emit term = GHC.inline runCekDeBruijnInline params mode emit term
  {-# NOINLINE runCekDeBruijn #-}

instance RunCek CountingSt DefaultUni DefaultFun
instance RunCek (TallyingSt DefaultFun) DefaultUni DefaultFun
