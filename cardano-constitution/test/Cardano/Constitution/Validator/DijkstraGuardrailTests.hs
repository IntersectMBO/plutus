{-# LANGUAGE NumericUnderscores #-}

{-| Fixed cases for the guardrails that the Dijkstra constitution amendment adds or changes.
The expected results are written from the constitution text, not read from the JSON config.
The bounds follow draft v11; see "Dijkstra configuration" in the README. -}
module Cardano.Constitution.Validator.DijkstraGuardrailTests (tests) where

import Cardano.Constitution.Config (defaultConstitutionConfig, unConstitutionConfig)
import Cardano.Constitution.Data.Validator qualified as DV
import Cardano.Constitution.Validator qualified as V
import Data.Map.Strict qualified as Map
import Helpers.CekTests
import Helpers.TestBuilders
import PlutusLedgerApi.V3.ArbitraryContexts qualified as V3
import PlutusTx.Builtins (BuiltinData, mkConstr, mkI, mkList)
import Test.Tasty
import Test.Tasty.HUnit

-- Numeric keys and list positions are part of the ledger's ChangedParameters encoding.
tests :: TestTreeWithTestState
tests =
  const $
    testGroup
      "Dijkstra guardrails"
      [ testCase "Only the parameter-update tags the constitution names" $
          map fst (unConstitutionConfig defaultConstitutionConfig) @?= [0 .. 11] ++ [16 .. 48]
      , bounds 25 (security 51) (security 75) (security 50) (security 76)
      , bounds 26 (treasury 51) (treasury 100) (treasury 50) (treasury 101)
      , bounds 33 (fraction 15 1) (fraction 1000 1) (fraction 1499 100) (fraction 1001 1)
      , intBounds 34 409_600 1_572_864
      , intBounds 35 204_800 307_200
      , intBounds 36 23_040 28_160
      , bounds 37 (fraction 6 5) (fraction 3 2) (fraction 119 100) (fraction 151 100)
      , bounds 38 (set 1) (set 10_000) (set 0) (set 10_001)
      , check "38 may be unset" True 38 (mkConstr 1 [])
      , bounds 39 (fraction 0 1) (fraction 1 2) (fraction (-1) 10) (fraction 51 100)
      , intBounds 40 500 2_000
      , intBounds 41 2_000 6_000
      , intBounds 42 4_000 10_000
      , intBounds 43 250 2_000
      , bounds 44 (fraction 68 100) (fraction 90 100) (fraction 67 100) (fraction 91 100)
      , intBounds 45 15_000 600_000
      , check "maxEndorserBlockReferencesSize rejects zero" False 45 (mkI 0)
      , testGroup
          "Tag 46 (maxEndorserBlockTxsSize in bytes)"
          [ txsSize "accepts zero for deactivation" True 0
          , txsSize "accepts the first value above zero (MEBTS-02 is not script-checked)" True 1
          , txsSize
              "accepts a size below the Praos block body size (MEBTS-02 is not script-checked)"
              True
              90_111
          , txsSize "accepts the positive maximum" True 12_000_000
          , txsSize "rejects one above the positive maximum" False 12_000_001
          , txsSize "rejects negative values" False (-1)
          ]
      , bounds
          47
          (pair 1 1)
          (pair 7_000_000_000 2_000_000_000_000)
          (pair 0 1)
          (pair 7_000_000_001 1)
      , check "47 steps zero" False 47 (pair 1 0)
      , testGroup
          "Tag 47 below the Praos block limits (MEBEU-M-02 and MEBEU-S-02 are not script-checked)"
          [ check "accepts memory 71,999,999" True 47 (pair 71_999_999 1_000_000_000_000)
          , check "accepts steps 19,999,999,999" True 47 (pair 3_500_000_000 19_999_999_999)
          ]
      , check "47 steps above maximum" False 47 (pair 1 2_000_000_000_001)
      , check "47 memory negative" False 47 (pair (-1) 1)
      , check "47 steps negative" False 47 (pair 1 (-1))
      , intBounds 48 1_048_576 30_000_000
      , testGroup "Tags the constitution does not name (PARAM-01)" $
          [check ("rejects tag " ++ show tag) False tag (mkI 1) | tag <- unnamedTags]
            ++ [ checkProposal "accepts 11 and 16" True [(11, fraction 1 5), (16, mkI 170_000_000)]
               , checkProposal
                   "rejects 13 between 11 and 16"
                   False
                   [(11, fraction 1 5), (13, mkI 1), (16, mkI 170_000_000)]
               , checkProposal "accepts 48" True [(48, mkI 4_000_000)]
               , checkProposal "rejects 51 after 48" False [(48, mkI 4_000_000), (51, mkI 1)]
               ]
      ]
  where
    -- 12-15 sit between configured tags. 49-56 are Dijkstra parameters (Peras and
    -- reference-input fees) that the constitution leaves out until protocol version 13.
    unnamedTags = [12 .. 15] ++ [49 .. 56]
    txsSize label valid bytes = check (label ++ " (" ++ show bytes ++ ")") valid 46 (mkI bytes)
    security pct = mkList (replicate 4 (fraction 2 3) ++ [fraction pct 100])
    treasury pct = mkList (replicate 8 (fraction 2 3) ++ [fraction 4 5, fraction pct 100])
    fraction = pair
    pair a b = mkList [mkI a, mkI b]
    set n = mkConstr 0 [fraction n 1]
    intBounds tag lo hi = bounds tag (mkI lo) (mkI hi) (mkI (lo - 1)) (mkI (hi + 1))
    bounds tag lo hi below above =
      testGroup
        ("Tag " ++ show tag)
        [ check "lower accepted" True tag lo
        , check "upper accepted" True tag hi
        , check "lower rejected" False tag below
        , check "upper rejected" False tag above
        ]

check :: String -> Bool -> Integer -> BuiltinData -> TestTree
check label valid tag value = checkProposal label valid [(tag, value)]

-- | The changes must be in ascending tag order, as the ledger sends them.
checkProposal :: String -> Bool -> [(Integer, BuiltinData)] -> TestTree
checkProposal label valid changes = testCase label $ do
  let ctx = V3.mkFakeParameterChangeContext changes
      validators = Map.elems V.defaultValidatorsWithCodes
      dataValidators = Map.elems DV.defaultValidatorsWithCodes
  if valid
    then hsValidatorsAgreesAndPassAll validators ctx >> dataValidatorsAgreeAndPassAll dataValidators ctx
    else hsValidatorsAgreesAndErrAll validators ctx >> dataValidatorsAgreeAndErrAll dataValidators ctx
