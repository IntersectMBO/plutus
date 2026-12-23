{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE InstanceSigs #-}
{-# LANGUAGE MonoLocalBinds #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# OPTIONS_GHC -Wno-orphans #-}

module PlutusCore.Default.Cek () where

import PlutusCore.Default (DefaultUni)
import UntypedPlutusCore.Evaluation.Machine.Cek.ExBudgetMode
import UntypedPlutusCore.Evaluation.Machine.Cek.Internal
  ( MachineRunner
  , RunCek (runCekDeBruijn)
  , ThrowableBuiltins
  , runCekDeBruijnInline
  )

import GHC.Exts qualified as GHC (inline)

-- See Note [Passing specialized functions in class dictionaries].
-- Specializing the term annotation to () gave no measurable benefit in the validation
-- benchmarks, so we keep it polymorphic.
instance RunCek RestrictingSt DefaultUni where
  -- This signature lets GHC resolve initBudgeting to the restricting instance here.
  runCekDeBruijn :: ThrowableBuiltins DefaultUni fun => MachineRunner RestrictingSt DefaultUni fun ann
  -- Eta-expand so GHC's worker/wrapper transformation can unpack the machine parameters
  -- and pass the initial CPU and memory budgets unboxed to the specialized worker.
  runCekDeBruijn params mode emit term = GHC.inline runCekDeBruijnInline params mode emit term
  {-# NOINLINE runCekDeBruijn #-}

instance RunCek CountingSt DefaultUni
instance RunCek (TallyingSt fun) DefaultUni
