{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}

{-| Tests for script contexts containing lazy data-backed lists and maps.
See Note [Lazy off-chain conversions] in "PlutusTx.Data.List.Lazy". -}
module Spec.Data.Lazy (tests) where

import Control.Exception (evaluate)
import Control.Monad.Writer (runWriterT)
import PlutusCore.Default (DefaultFun (..), DefaultUni)
import PlutusCore.Evaluation.Error (EvaluationError (..))
import PlutusCore.Evaluation.ErrorWithCause (ErrorWithCause (..))
import PlutusCore.Evaluation.Machine.Exception (MachineError (..))
import PlutusCore.MkPlc (mkConstant)
import PlutusCore.Version (plcVersion110)
import PlutusLedgerApi.Common qualified as Common
import PlutusLedgerApi.Test.V3.EvaluationContext qualified as V3
import PlutusLedgerApi.V1.Scripts (Datum (..), DatumHash, Redeemer (..))
import PlutusLedgerApi.V3 (mkEvaluationContext)
import PlutusLedgerApi.V3.Data.Contexts qualified as V3
import PlutusTx.Builtins.Internal (BuiltinData)
import PlutusTx.Data.AssocMap qualified as Map
import PlutusTx.Data.AssocMap.Lazy qualified as Map.Lazy
import PlutusTx.Data.List.Lazy qualified as List.Lazy
import PlutusTx.IsData.Class (toBuiltinData, toData)
import Spec.Data.Instances (txInfo)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertFailure, testCase, (@?=))
import UntypedPlutusCore qualified as UPLC

tests :: TestTree
tests =
  testGroup
    "Lazy script contexts"
    [ testCase "building a ScriptContext doesn't evaluate the lists and maps" $
        evaluate (scriptContext bottomTxInfo) >> pure ()
    , testCase "reading a field doesn't evaluate the other lists and maps" $
        V3.txInfoFee bottomTxInfo @?= 0
    , testCase "the encoding is the same as for a strict ScriptContext" $
        toData (scriptContext (withDatums (Map.Lazy.unsafeFromSOPList datums)))
          @?= toData (scriptContext (withDatums (Map.unsafeFromSOPList datums)))
    , testCase "a script that reads a valid datum succeeds" $
        evaluateWithDatum readDatum (toBuiltinData (1 :: Integer)) >>= \case
          Right _ -> pure ()
          Left err -> assertFailure $ show err
    , -- The following two document what happens when the lazy functions are used incorrectly
      testCase "a script that doesn't read a throwing datum succeeds" $
        evaluateWithDatum readFee bottom >>= \case
          Right _ -> pure ()
          Left err -> assertFailure $ show err
    , testCase "a script that reads a throwing datum fails with PanicMachineError" $
        evaluateWithDatum readDatum bottom >>= \case
          Left (Common.CekError (ErrorWithCause (StructuralError PanicMachineError {}) _)) -> pure ()
          Left err -> assertFailure $ "unexpected error: " <> show err
          Right _ -> assertFailure "unexpected success"
    ]
  where
    datums = [("aa", Datum (toBuiltinData (1 :: Integer))), ("bb", Datum (toBuiltinData ()))]

bottom :: a
bottom = error "forced"

bottomTxInfo :: V3.TxInfo
bottomTxInfo =
  (txInfo [])
    { V3.txInfoInputs = List.Lazy.fromSOP bottom
    , V3.txInfoOutputs = List.Lazy.concat bottom
    , V3.txInfoWdrl = Map.Lazy.unsafeFromSOPList bottom
    , V3.txInfoData = Map.Lazy.unsafeFromSOPList bottom
    }

withDatums :: Map.Map DatumHash Datum -> V3.TxInfo
withDatums datums = (txInfo []) {V3.txInfoData = datums}

scriptContext :: V3.TxInfo -> V3.ScriptContext
scriptContext info =
  V3.ScriptContext info (Redeemer (toBuiltinData ())) (V3.MintingScript "dd")

{-| Evaluate a script the way the ledger does, with a script context whose 'V3.txInfoData' lazily
contains the given datum. -}
evaluateWithDatum
  :: Term -> BuiltinData -> IO (Either Common.EvaluationError Common.ExBudget)
evaluateWithDatum body datum = do
  evalCtx <-
    either (assertFailure . show) (pure . fst) . runWriterT . mkEvaluationContext $
      fmap snd V3.costModelParamsForTesting
  script <-
    either (assertFailure . show) pure $
      Common.deserialiseScript Common.PlutusV3 Common.changPV serialised
  pure . snd $
    Common.evaluateScriptCounting
      Common.PlutusV3
      Common.changPV
      Common.Quiet
      evalCtx
      script
      [toData . scriptContext . withDatums $ Map.Lazy.unsafeFromSOPList [("aa", Datum datum)]]
  where
    -- \ctx -> (\_ -> ()) body
    serialised =
      Common.serialiseUPLC . UPLC.Program () plcVersion110 . lam $
        lam (mkConstant () ()) `app` body

type Term = UPLC.Term UPLC.DeBruijn DefaultUni DefaultFun ()

-- | Reads 'V3.txInfoFee'.
readFee :: Term
readFee = builtin UnIData `app` index 3 txInfoFields

-- | Reads the first datum in 'V3.txInfoData' as an integer.
readDatum :: Term
readDatum =
  builtin UnIData
    `app` ( UPLC.Force () (UPLC.Force () (builtin SndPair))
              `app` index 0 (builtin UnMapData `app` index 10 txInfoFields)
          )

-- | The fields of the 'V3.TxInfo' in the script context, which is the variable in scope.
txInfoFields :: Term
txInfoFields = fields (index 0 (fields (UPLC.Var () (UPLC.DeBruijn 1))))
  where
    fields t = UPLC.Force () (UPLC.Force () (builtin SndPair)) `app` (builtin UnConstrData `app` t)

index :: Int -> Term -> Term
index n t = UPLC.Force () (builtin HeadList) `app` (iterate tailList t !! n)
  where
    tailList = app (UPLC.Force () (builtin TailList))

builtin :: DefaultFun -> Term
builtin = UPLC.Builtin ()

app :: Term -> Term -> Term
app = UPLC.Apply ()

lam :: Term -> Term
lam = UPLC.LamAbs () (UPLC.DeBruijn 0)
