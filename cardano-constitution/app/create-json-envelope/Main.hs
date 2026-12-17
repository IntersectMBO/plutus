{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE OverloadedStrings #-}

module Main where

import Cardano.Constitution.Validator.Sorted (defaultConstitutionCode)
import PlutusLedgerApi.Envelope (writeCodeEnvelope)
import System.Environment (getArgs)
import System.Exit (die)

main :: IO ()
main =
  getArgs >>= \case
    [file] ->
      writeCodeEnvelope
        "Guardrails script for Dijkstra"
        defaultConstitutionCode
        file
    _ -> die "USAGE: create-json-envelope OUT_FILE"
