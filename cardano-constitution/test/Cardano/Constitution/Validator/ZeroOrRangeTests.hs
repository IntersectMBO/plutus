{-# LANGUAGE NumericUnderscores #-}
{-# LANGUAGE OverloadedStrings #-}

module Cardano.Constitution.Validator.ZeroOrRangeTests (tests) where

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
import PlutusTx.Builtins (mkI)
import Test.Tasty
import Test.Tasty.HUnit

rangeConfig :: ConstitutionConfig
rangeConfig = either error id $ Aeson.eitherDecode configJSON
  where
    configJSON =
      BSL.unlines
        [ "{"
        , "  \"0\": {\"type\": \"uint\", \"predicates\": [{\"zeroOrRange\": {\"min\": 300000, \"max\": 600000}}]},"
        , "  \"1\": {\"type\": \"integer\", \"predicates\": [{\"zeroOrRange\": {\"min\": 1, \"max\": 1}}]},"
        , "  \"2\": {\"type\": \"integer\", \"predicates\": ["
        , "    {\"zeroOrRange\": {\"min\": 10, \"max\": 30}},"
        , "    {\"zeroOrRange\": {\"min\": 20, \"max\": 40}},"
        , "    {\"notEqual\": 0}"
        , "  ]}"
        , "}"
        ]

tests :: TestTreeWithTestState
tests =
  testGroup'
    "ZeroOrRange"
    [ const $
        testGroup "Positive range" $
          rangeCases 0 [0, 300_000, 450_000, 600_000] [-1, 1, 299_999, 600_001]
    , const $ testGroup "Singleton range" $ rangeCases 1 [0, 1] [-1, 2]
    , const $ testGroup "Combined predicates" $ rangeCases 2 [20, 30] [0, 19, 31]
    ]
  where
    validators =
      [ (S.constitutionValidator rangeConfig, S.mkConstitutionCode rangeConfig)
      , (U.constitutionValidator rangeConfig, U.mkConstitutionCode rangeConfig)
      ]
    dataValidators =
      [ (DS.constitutionValidator rangeConfig, DS.mkConstitutionCode rangeConfig)
      , (DU.constitutionValidator rangeConfig, DU.mkConstitutionCode rangeConfig)
      ]
    rangeCases key accepted rejected =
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
    proposal key value = V3.mkFakeParameterChangeContext [(key, mkI value)]
