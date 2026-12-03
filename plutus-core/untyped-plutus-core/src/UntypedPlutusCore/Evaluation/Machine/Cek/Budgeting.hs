{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE FunctionalDependencies #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}

module UntypedPlutusCore.Evaluation.Machine.Cek.Budgeting
  ( CekBudgeting (runCekDeBruijn)
  , runCekDeBruijnRestricting
  ) where

import PlutusCore.Default (DefaultFun, DefaultUni)
import PlutusCore.Evaluation.Machine.ExBudget (ExRestrictingBudget)
import UntypedPlutusCore.Evaluation.Machine.Cek.ExBudgetMode
import UntypedPlutusCore.Evaluation.Machine.Cek.Internal hiding (runCekDeBruijn)
import UntypedPlutusCore.Evaluation.Machine.Cek.Internal qualified as Internal
import UntypedPlutusCore.Evaluation.Machine.CommonAPI (MachineRunner)

{-| An 'ExRestrictingBudget' selects the machine with restricting spending inlined.
An 'ExBudgetMode' runs on the generic machine and determines its own final state. -}
class CekBudgeting budget cost | budget -> cost where
  runCekDeBruijn :: MachineRunner budget cost DefaultUni DefaultFun ann

-- The equalities infer the builtin types of polymorphic modes such as @counting@.
instance (u ~ DefaultUni, f ~ DefaultFun) => CekBudgeting (ExBudgetMode cost u f) cost where
  runCekDeBruijn = Internal.runCekDeBruijn

instance CekBudgeting ExRestrictingBudget RestrictingSt where
  runCekDeBruijn = runCekDeBruijnRestricting

-- | Run with restricting spending inlined, including for machines with custom builtins.
runCekDeBruijnRestricting
  :: ThrowableBuiltins uni fun
  => MachineRunner ExRestrictingBudget RestrictingSt uni fun ann
runCekDeBruijnRestricting params limit emit term =
  Internal.runCekDeBruijnWith params (restricting limit) emit term
{-# SPECIALIZE runCekDeBruijnRestricting ::
  MachineRunner ExRestrictingBudget RestrictingSt DefaultUni DefaultFun ann
  #-}
