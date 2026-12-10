{-# LANGUAGE NumericUnderscores #-}
{-# LANGUAGE OverloadedStrings #-}

-- | Tests for parameters whose predicates list alternatives (`anyOf`).
module Cardano.Constitution.Validator.AnyOfTests (tests) where

import Cardano.Constitution.Config
import Cardano.Constitution.Validator.Data.Sorted qualified as DS
import Cardano.Constitution.Validator.Data.Unsorted qualified as DU
import Cardano.Constitution.Validator.Sorted qualified as S
import Cardano.Constitution.Validator.Unsorted qualified as U
import Data.Aeson qualified as Aeson
import Data.ByteString.Lazy.Char8 qualified as BSL
import Helpers.CekTests
import Helpers.TestBuilders
import PlutusLedgerApi.V3.ArbitraryContexts qualified as V3
import PlutusTx.Builtins (BuiltinData)
import PlutusTx.IsData.Class (ToData (..))
import PlutusTx.NonCanonicalRational
import PlutusTx.Ratio qualified as Tx
import Test.Tasty
import Test.Tasty.HUnit

anyOfConfig :: ConstitutionConfig
anyOfConfig = either error id $ Aeson.eitherDecode configJSON
  where
    configJSON =
      BSL.unlines
        [ "{"
        , "  \"0\": {\"type\": \"uint\", \"predicates\": {\"anyOf\": ["
        , "    [{\"minValue\": 0}, {\"maxValue\": 0}],"
        , "    [{\"minValue\": 300000}, {\"maxValue\": 600000}]"
        , "  ]}},"
        , "  \"1\": {\"type\": \"integer\", \"predicates\": {\"anyOf\": ["
        , "    [{\"minValue\": 10}, {\"maxValue\": 20}],"
        , "    [{\"minValue\": 30}, {\"maxValue\": 40}]"
        , "  ]}},"
        , "  \"2\": {\"type\": \"integer\", \"predicates\": {\"anyOf\": ["
        , "    [{\"minValue\": 10}, {\"maxValue\": 20}, {\"notEqual\": 15}],"
        , "    [{\"minValue\": 15}, {\"maxValue\": 15}]"
        , "  ]}},"
        , "  \"3\": {\"type\": \"unit_interval\", \"predicates\": {\"anyOf\": ["
        , "    [{\"minValue\": {\"numerator\": 0, \"denominator\": 1}},"
        , "     {\"maxValue\": {\"numerator\": 0, \"denominator\": 1}}],"
        , "    [{\"minValue\": {\"numerator\": 1, \"denominator\": 10}},"
        , "     {\"maxValue\": {\"numerator\": 3, \"denominator\": 10}}]"
        , "  ]}},"
        , "  \"4\": {\"type\": \"integer\", \"optional\": true, \"predicates\": {\"anyOf\": ["
        , "    [{\"minValue\": 0}, {\"maxValue\": 0}],"
        , "    [{\"minValue\": 5}, {\"maxValue\": 9}]"
        , "  ]}}"
        , "}"
        ]

tests :: TestTreeWithTestState
tests =
  testGroup'
    "AnyOf"
    [ const $
        testGroup "Zero or a range" $
          cases 0 (int <$> [0, 300_000, 450_000, 600_000]) (int <$> [-1, 1, 299_999, 600_001])
    , const $
        testGroup "Two ranges" $
          cases 1 (int <$> [10, 15, 20, 30, 40]) (int <$> [9, 21, 25, 29, 41])
    , const $
        testGroup "Value excluded by one alternative, allowed by another" $
          cases 2 (int <$> [10, 14, 15, 16, 20]) (int <$> [9, 21])
    , const $
        testGroup "Rational parameter" $
          cases
            3
            [ratio 0 1, ratio 1 10, ratio 1 5, ratio 3 10]
            [ratio 1 20, ratio 1 2]
    , const $
        testGroup "Optional parameter" $
          cases 4 (nothing : (just <$> [0, 5, 9])) (just <$> [1, 4, 10])
    ]
  where
    validators =
      [ (S.constitutionValidator anyOfConfig, S.mkConstitutionCode anyOfConfig)
      , (U.constitutionValidator anyOfConfig, U.mkConstitutionCode anyOfConfig)
      ]
    dataValidators =
      [ (DS.constitutionValidator anyOfConfig, DS.mkConstitutionCode anyOfConfig)
      , (DU.constitutionValidator anyOfConfig, DU.mkConstitutionCode anyOfConfig)
      ]
    cases :: ParamKey -> [BuiltinData] -> [BuiltinData] -> [TestTree]
    cases key accepted rejected =
      [ testCase ("accepts " <> show value) $ do
          let ctx = proposal key value
          hsValidatorsAgreesAndPassAll validators ctx
          dataValidatorsAgreeAndPassAll dataValidators ctx
      | value <- accepted
      ]
        <> [ testCase ("rejects " <> show value) $ do
               let ctx = proposal key value
               hsValidatorsAgreesAndErrAll validators ctx
               dataValidatorsAgreeAndErrAll dataValidators ctx
           | value <- rejected
           ]
    proposal key value = V3.mkFakeParameterChangeContext [(key, value)]

int :: Integer -> BuiltinData
int = toBuiltinData

just :: Integer -> BuiltinData
just = toBuiltinData . Just

nothing :: BuiltinData
nothing = toBuiltinData (Nothing :: Maybe Integer)

ratio :: Integer -> Integer -> BuiltinData
ratio n d = toBuiltinData $ NonCanonicalRational $ Tx.unsafeRatio n d
