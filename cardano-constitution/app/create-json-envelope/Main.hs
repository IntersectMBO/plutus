{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE OverloadedStrings #-}

module Main where

import Cardano.Constitution.Validator.Sorted (defaultConstitutionCode)
import PlutusLedgerApi.Common (PlutusLedgerLanguage (PlutusV3))
import PlutusLedgerApi.Envelope (writeCodeEnvelopeForVersion)
import System.Environment (getArgs)
import System.Exit (die)

main :: IO ()
main =
  getArgs >>= \case
    [file] ->
      writeCodeEnvelopeForVersion
        PlutusV3
        "Guardrails script for Dijkstra"
        defaultConstitutionCode
        file
    _ -> die "USAGE: create-json-envelope OUT_FILE"
