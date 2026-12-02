{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE FunctionalDependencies #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}

module UntypedPlutusCore.Evaluation.Machine.Cek.Budgeting
  ( CekBudgeting (runCekDeBruijn)
  ) where

import PlutusCore.DeBruijn (NamedDeBruijn)
import PlutusCore.Evaluation.Machine.ExBudget (ExRestrictingBudget)
import PlutusCore.Evaluation.Machine.MachineParameters (MachineParameters)
import UntypedPlutusCore.Evaluation.Machine.Cek.CekMachineCosts (CekMachineCosts)
import UntypedPlutusCore.Evaluation.Machine.Cek.ExBudgetMode
import UntypedPlutusCore.Evaluation.Machine.Cek.Internal hiding (runCekDeBruijn)
import UntypedPlutusCore.Evaluation.Machine.Cek.Internal qualified as Internal

{-| An 'ExRestrictingBudget' selects the machine with restricting spending inlined.
An 'ExBudgetMode' runs on the generic machine and determines its own final state. -}
class CekBudgeting budget uni fun cost | budget -> cost where
  runCekDeBruijn
    :: ThrowableBuiltins uni fun
    => MachineParameters CekMachineCosts fun (CekValue uni fun ann)
    -> budget
    -> EmitterMode uni fun
    -> NTerm uni fun ann
    -> CekReport cost NamedDeBruijn uni fun

-- The equalities let the machine parameters fix the types of polymorphic modes like 'counting'.
instance (u ~ uni, f ~ fun) => CekBudgeting (ExBudgetMode cost u f) uni fun cost where
  runCekDeBruijn = Internal.runCekDeBruijn

-- Expand the machine here so that its spending loops see the concrete restricting spender.
-- All callers supplying a limit share this compiled machine.
instance CekBudgeting ExRestrictingBudget uni fun RestrictingSt where
  runCekDeBruijn params limit emit term =
    Internal.runCekDeBruijnWith params (restricting limit) emit term
  {-# NOINLINE runCekDeBruijn #-}
