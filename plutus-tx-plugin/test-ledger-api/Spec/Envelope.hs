{-# LANGUAGE DataKinds #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE TemplateHaskell #-}

module Spec.Envelope where

import Control.Exception (ErrorCall, evaluate, try)
import Data.Either (isLeft)
import PlutusCore.Data qualified as Data
import PlutusCore.Default (someValue)
import PlutusCore.Value qualified as Value
import PlutusLedgerApi.Envelope (writeCodeEnvelope)
import PlutusLedgerApi.V4 qualified as V4
import PlutusLedgerApi.V5 qualified as V5
import PlutusTx qualified
import PlutusTx.Builtins.Internal (BuiltinData (..))
import PlutusTx.Eval (evalResult, evaluateCompiledCode)
import PlutusTx.Prelude qualified as P
import Spec.V5.Encoding qualified as Native
import System.FilePath ((</>))
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Golden (goldenVsFile)
import Test.Tasty.HUnit (assertBool, testCase, (@?=))
import UntypedPlutusCore qualified as UPLC

tests :: TestTree
tests =
  testGroup
    "Envelope"
    [ testTrivialEnvelope
    , testCase "native Data selects branch six and safe integer decoding returns Nothing" $ do
        let datum = PlutusTx.liftCodeDef (BuiltinData (Data.V Value.empty))
            run f = evalResult $ evaluateCompiledCode (PlutusTx.unsafeApplyCode f datum)
        run Native.classify @?= Right (UPLC.Constant () (someValue (5 :: Integer)))
        run Native.decodeInteger @?= Right (UPLC.Constant () (someValue (-1 :: Integer)))
    , testCase "V4 packages G and V5 packages H" $ do
        let legacy = $$(PlutusTx.compile [||(2 :: Integer) P.+ 2||])
            rejected bytes = isLeft <$> (try (evaluate bytes >> pure ()) :: IO (Either ErrorCall ()))
        _ <- evaluate (V4.serialiseCompiledCode legacy)
        _ <- evaluate (V5.serialiseCompiledCode Native.classify)
        assertBool "V4 packaged H" =<< rejected (V4.serialiseCompiledCode Native.classify)
        assertBool "V5 packaged G" =<< rejected (V5.serialiseCompiledCode legacy)
    ]

testTrivialEnvelope :: TestTree
testTrivialEnvelope =
  goldenVsFile "writeCodeEnvelope produces expected JSON" golden actual $
    writeCodeEnvelope
      "A trivial function that computes 2 + 2"
      $$(PlutusTx.compile [||(2 :: Integer) P.+ 2||])
      actual
  where
    basePath :: FilePath
    basePath = "test-ledger-api/golden"

    actual :: FilePath
    actual = basePath </> "envelope.actual.json"

    golden :: FilePath
    golden = basePath </> "envelope.json"
