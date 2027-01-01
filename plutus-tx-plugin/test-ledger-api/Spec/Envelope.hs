{-# LANGUAGE DataKinds #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE TemplateHaskell #-}

module Spec.Envelope where

import PlutusLedgerApi.Common (PlutusLedgerLanguage (PlutusV3))
import PlutusLedgerApi.Envelope (writeCodeEnvelopeForVersion)
import PlutusTx qualified
import PlutusTx.Prelude qualified as P
import System.FilePath ((</>))
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Golden (goldenVsFile)

tests :: TestTree
tests = testGroup "Envelope" [testTrivialEnvelope]

testTrivialEnvelope :: TestTree
testTrivialEnvelope =
  goldenVsFile "writeCodeEnvelopeForVersion produces expected JSON" golden actual $
    writeCodeEnvelopeForVersion
      PlutusV3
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
