{-# LANGUAGE ImplicitParams #-}
{-# LANGUAGE LambdaCase #-}

module AnyProgram.Run
  ( runRun
  ) where

import AnyProgram.Compile
import AnyProgram.IO
import AnyProgram.With
import Common
import Control.Monad
import Data.Text (unpack)
import GetOpt
import PlutusCore as PLC
import PlutusCore.Evaluation.Machine.Ck as PLC
import PlutusCore.Evaluation.Machine.ExBudget
import PlutusCore.Evaluation.Machine.ExBudgetingDefaults
import PlutusPrelude
import Types
import UntypedPlutusCore as UPLC
import UntypedPlutusCore.Evaluation.Machine.Cek as UPLC

runRun
  :: (?opts :: Opts)
  => SLang s -> FromLang s -> IO ()
runRun = \case
  SPlc sN _ ->
    plcToOutName sN SName
      -- TODO: use proper errors, not unsafeFromRight
      >>> unsafeFromRight @FreeVariableError
      >>> runPlc
  SUplc sN sA ->
    withA @Typeable sA $
      uplcToOutName sN SNamedDeBruijn
        -- TODO: use proper errors, not unsafeFromRight
        >>> unsafeFromRight @FreeVariableError
        >>> runUplc
  -- we could compile pir further to plc and run that, but it feels "dishonest".
  SPir {} -> const $ failE "Cannot run a pir program."
  SData {} -> const $ failE "Cannot run data as a program."

-- TODO: add a semantic variant here to get the right machine parameters
runPlc
  :: (?opts :: Opts)
  => PLC.Program TyName Name DefaultUni DefaultFun a -> IO ()
runPlc (PLC.Program _ _ t)
  | Nothing <- _budget ?opts =
      -- CK machine currently only works with ann==() , so we void before
      case PLC.runCk defaultBuiltinsRuntimeForTesting def False (void t) of
        (Left errorWithCause, logs) -> do
          for_ logs (printE . unpack)
          failE $ show errorWithCause
        (Right finalTerm, logs) -> do
          for_ logs (printE . unpack)
          printE "Execution succeeded. Final Term:"
          -- TODO: lift the final term back to the target singleton
          printE "Execution succeeded. Final Term:"
          printE $ show $ prettyWithStyle (_prettyStyle ?opts) finalTerm
  | otherwise = failE "Budget limiting/accounting is not possible for TPLC."

-- TODO: add a semantic variant here to get the right machine parameters
runUplc
  :: (?opts :: Opts, Typeable a)
  => UPLC.UnrestrictedProgram NamedDeBruijn DefaultUni DefaultFun a -> IO ()
runUplc (UPLC.UnrestrictedProgram (UPLC.Program _ _ t)) =
  case UPLC.cekResultToEither result of
    Left errorWithCause -> do
      for_ logs (printE . unpack)
      failE $ show errorWithCause
    Right finalTerm -> do
      for_ logs (printE . unpack)
      -- TODO: lift the final term back to the target singleton
      printE "Execution succeeded. Final Term:"
      printE $ show $ prettyWithStyle (_prettyStyle ?opts) finalTerm
      case _budget ?opts of
        Nothing -> printE $ "Used budget: " <> show finalBudget
        Just startBudget -> do
          printE $ "Remaining budget: " <> show finalBudget
          printE $ "Used budget: " <> show (startBudget `minusExBudget` finalBudget)
  where
    UPLC.CekReport result finalBudget logs = case _budget ?opts of
      Just budgetLimit -> run (restricting (ExRestrictingBudget budgetLimit)) $ \(RestrictingSt b) -> unExRestrictingBudget b
      Nothing -> run counting $ \(CountingSt b) -> b

    run
      :: RunCek cost DefaultUni DefaultFun
      => ExBudgetMode cost DefaultUni DefaultFun
      -> (cost -> ExBudget)
      -> CekReport ExBudget NamedDeBruijn DefaultUni DefaultFun
    run budgetMode getBudget =
      let report = UPLC.runCekDeBruijn defaultCekParametersForTesting budgetMode logEmitter t
       in report {_cekReportCost = getBudget (_cekReportCost report)}
