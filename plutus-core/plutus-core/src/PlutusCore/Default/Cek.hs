{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# OPTIONS_GHC -Wno-orphans #-}

module PlutusCore.Default.Cek () where

import PlutusCore.Default (DefaultFun, DefaultUni)
import UntypedPlutusCore.Evaluation.Machine.Cek.ExBudgetMode
import UntypedPlutusCore.Evaluation.Machine.Cek.Internal
  ( ExBudgetRunner
  , MachineRunner
  , RunCek (runCekDeBruijn)
  , runCekDeBruijnWorker
  )

-- Keep the specialized loops here when a caller inlines its ledger API wrapper.
instance RunCek (Restricting DefaultFun) DefaultUni DefaultFun where
  runCekDeBruijn params cost emit term = runCekDeBruijnWorker params (toExBudgetMode cost) emit term
  {-# NOINLINE runCekDeBruijn #-}

-- The off-chain modes share the default-builtins loop with a runtime spender.
runWithExBudgetMode
  :: ExBudgetRunner cost DefaultUni DefaultFun ann
runWithExBudgetMode = runCekDeBruijnWorker
{-# NOINLINE runWithExBudgetMode #-}

runWithBudgetMode
  :: CekBudgetMode cost DefaultFun => MachineRunner cost DefaultUni DefaultFun ann
runWithBudgetMode params cost = runWithExBudgetMode params (toExBudgetMode cost)

instance RunCek (Counting DefaultFun) DefaultUni DefaultFun where
  runCekDeBruijn = runWithBudgetMode

instance RunCek (Tallying DefaultFun) DefaultUni DefaultFun where
  runCekDeBruijn = runWithBudgetMode

instance Monoid st => RunCek (MonoidalBudgeting st DefaultFun) DefaultUni DefaultFun where
  runCekDeBruijn = runWithBudgetMode
