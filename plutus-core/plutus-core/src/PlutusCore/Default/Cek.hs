{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# OPTIONS_GHC -Wno-orphans #-}

module PlutusCore.Default.Cek () where

import PlutusCore.Default (DefaultFun, DefaultUni)
import UntypedPlutusCore.Evaluation.Machine.Cek.ExBudgetMode
import UntypedPlutusCore.Evaluation.Machine.Cek.Internal
  ( MachineRunner
  , RunCek (runCekDeBruijn)
  , runCekDeBruijnWorker
  )

-- Saturate the worker so GHC unboxes the parameters at the specialized entry point.
instance RunCek RestrictingSt DefaultUni DefaultFun where
  runCekDeBruijn params mode emit term = runCekDeBruijnWorker params mode emit term
  {-# NOINLINE runCekDeBruijn #-}

-- The off-chain modes share the default-builtins loop with a runtime spender.
runWithBudgetMode
  :: InitBudget cost DefaultUni DefaultFun => MachineRunner cost DefaultUni DefaultFun ann
runWithBudgetMode params mode emit term = runCekDeBruijnWorker params mode emit term
{-# NOINLINE runWithBudgetMode #-}

instance RunCek CountingSt DefaultUni DefaultFun where
  runCekDeBruijn = runWithBudgetMode

instance RunCek (TallyingSt DefaultFun) DefaultUni DefaultFun where
  runCekDeBruijn = runWithBudgetMode
