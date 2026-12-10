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

-- Keep the specialized loops here when a caller inlines its ledger API wrapper.
instance RunCek Restricting DefaultUni DefaultFun where
  runCekDeBruijn params mode emit term = runCekDeBruijnWorker params (toExBudgetMode mode) emit term
  {-# NOINLINE runCekDeBruijn #-}

instance RunCek (ExBudgetMode cost) DefaultUni DefaultFun where
  runCekDeBruijn = runCekDeBruijnWorker
  {-# NOINLINE runCekDeBruijn #-}

-- The off-chain modes share the default-builtins loop with a runtime spender.
runWithBudgetMode
  :: CekBudgetMode mode DefaultFun => MachineRunner mode DefaultUni DefaultFun ann
runWithBudgetMode params mode = runCekDeBruijn params (toExBudgetMode mode)

instance RunCek Counting DefaultUni DefaultFun where
  runCekDeBruijn = runWithBudgetMode

instance RunCek Tallying DefaultUni DefaultFun where
  runCekDeBruijn = runWithBudgetMode

instance Monoid cost => RunCek (MonoidalBudgeting cost) DefaultUni DefaultFun where
  runCekDeBruijn = runWithBudgetMode
