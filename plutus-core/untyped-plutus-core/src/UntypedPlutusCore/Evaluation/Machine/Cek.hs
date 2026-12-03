{-# LANGUAGE TypeOperators #-}

-- | The API to the CEK machine.
module UntypedPlutusCore.Evaluation.Machine.Cek
  ( -- * Running the machine
    runCek
  , runCekDeBruijn
  , runCekNoEmit
  , runCekNoEmitWithMode
  , evaluateCek
  , evaluateCekNoEmit
  , EvaluationResult (..)
  , splitStructuralOperational
  , unsafeSplitStructuralOperational

    -- * Errors
  , CekUserError (..)
  , ErrorWithCause (..)
  , CekEvaluationException
  , EvaluationError (..)

    -- * Costing
  , ExBudgetCategory (..)
  , CekBudgetSpender (..)
  , ExBudgetMode (..)
  , ExRestrictingBudget (..)
  , CekBudgeting
  , StepKind (..)
  , CekExTally (..)
  , CountingSt (..)
  , TallyingSt (..)
  , RestrictingSt (..)
  , CekMachineCosts

    -- ** Costing modes
  , monoidalBudgeting
  , counting
  , tallying
  , restricting
  , restrictingLarge
  , restrictingEnormous
  , largeBudget
  , enormousBudget

    -- * Emitter modes
  , noEmitter
  , logEmitter
  , logWithTimeEmitter
  , logWithBudgetEmitter
  , logWithCallTraceEmitter

    -- * Misc
  , BuiltinsRuntime (..)
  , CekResult (..)
  , CekReport (..)
  , cekResultToEither
  , CekValue (..)
  , DischargeResult (..)
  , dischargeResultToTerm
  , readKnownCek
  , Hashable
  , ThrowableBuiltins
  )
where

import UntypedPlutusCore.Core
import UntypedPlutusCore.Evaluation.Machine.Cek.Budgeting
import UntypedPlutusCore.Evaluation.Machine.Cek.CekMachineCosts
import UntypedPlutusCore.Evaluation.Machine.Cek.EmitterMode
import UntypedPlutusCore.Evaluation.Machine.Cek.ExBudgetMode
import UntypedPlutusCore.Evaluation.Machine.Cek.Internal hiding (runCekDeBruijn)
import UntypedPlutusCore.Evaluation.Machine.CommonAPI qualified as Common

import PlutusCore.Builtin
import PlutusCore.Default (DefaultFun, DefaultUni)
import PlutusCore.Evaluation.Machine.ExBudget (ExRestrictingBudget (..), largeBudget)
import PlutusCore.Evaluation.Machine.MachineParameters
import PlutusCore.Name.Unique

import Data.Text (Text)

{-| Evaluate a term using the CEK machine with logging enabled and keep track of costing.
A wrapper around the internal runCek to debruijn input and undebruijn output.
*THIS FUNCTION IS PARTIAL if the input term contains free variables* -}
runCek
  :: CekBudgeting budget cost
  => MachineParameters CekMachineCosts DefaultFun (CekValue DefaultUni DefaultFun ann)
  -> budget
  -> EmitterMode DefaultUni DefaultFun
  -> Term Name DefaultUni DefaultFun ann
  -> CekReport cost Name DefaultUni DefaultFun
runCek = Common.runCek runCekDeBruijn

{-| Evaluate a term using the CEK machine with logging disabled and keep track of costing.
*THIS FUNCTION IS PARTIAL if the input term contains free variables* -}
runCekNoEmit
  :: CekBudgeting budget cost
  => MachineParameters CekMachineCosts DefaultFun (CekValue DefaultUni DefaultFun ann)
  -> budget
  -> Term Name DefaultUni DefaultFun ann
  -> ( Either
         (CekEvaluationException Name DefaultUni DefaultFun)
         (Term Name DefaultUni DefaultFun ())
     , cost
     )
runCekNoEmit = Common.runCekNoEmit runCekDeBruijn

{-| Evaluate a term with an explicit budgeting mode and logging disabled.
This runner also supports custom builtins.
*THIS FUNCTION IS PARTIAL if the input term contains free variables* -}
runCekNoEmitWithMode
  :: ThrowableBuiltins uni fun
  => MachineParameters CekMachineCosts fun (CekValue uni fun ann)
  -> ExBudgetMode cost uni fun
  -> Term Name uni fun ann
  -> (Either (CekEvaluationException Name uni fun) (Term Name uni fun ()), cost)
runCekNoEmitWithMode = Common.runCekNoEmit Common.runCekDeBruijn

{-| Evaluate a term using the CEK machine with logging enabled.
*THIS FUNCTION IS PARTIAL if the input term contains free variables* -}
evaluateCek
  :: ThrowableBuiltins uni fun
  => EmitterMode uni fun
  -> MachineParameters CekMachineCosts fun (CekValue uni fun ann)
  -> Term Name uni fun ann
  -> (Either (CekEvaluationException Name uni fun) (Term Name uni fun ()), [Text])
evaluateCek = Common.evaluateCek runCekDeBruijnRestricting enormousBudget

{-| Evaluate a term using the CEK machine with logging disabled.
*THIS FUNCTION IS PARTIAL if the input term contains free variables* -}
evaluateCekNoEmit
  :: ThrowableBuiltins uni fun
  => MachineParameters CekMachineCosts fun (CekValue uni fun ann)
  -> Term Name uni fun ann
  -> Either (CekEvaluationException Name uni fun) (Term Name uni fun ())
evaluateCekNoEmit = Common.evaluateCekNoEmit runCekDeBruijnRestricting enormousBudget

{-| Unlift a value using the CEK machine.
*THIS FUNCTION IS PARTIAL if the input term contains free variables* -}
readKnownCek
  :: (ThrowableBuiltins uni fun, ReadKnown (Term Name uni fun ()) a)
  => MachineParameters CekMachineCosts fun (CekValue uni fun ann)
  -> Term Name uni fun ann
  -> Either (CekEvaluationException Name uni fun) a
readKnownCek = Common.readKnownCek runCekDeBruijnRestricting enormousBudget
