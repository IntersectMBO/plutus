{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE TemplateHaskell #-}

{-| Test that the "examples"" inside the defaultConstitutionJSONSchema,
can be parsed with aeson. Usually the json-schema validators ignore these examples. -}
module Cardano.Constitution.Config.Tests
  ( tests
  ) where

import Cardano.Constitution.Config
import Cardano.Constitution.DataFilePaths as DFP

import Data.Aeson as Aeson
import Data.Aeson.THReader as Aeson
import Data.Aeson.Types as Aeson
import Data.ByteString.Lazy.Char8 qualified as BSL
import Data.Either
import Helpers.TestBuilders
import Test.Tasty (testGroup)
import Test.Tasty.HUnit (assertBool, testCase)
import Test.Tasty.QuickCheck

defaultConstitutionJSONSchema :: Aeson.Value
defaultConstitutionJSONSchema =
  $$(Aeson.readJSONFromFile DFP.defaultConstitutionJSONSchemaFile)

{-| All the examples in the JSON schema are parseable as a list of ConstitutionConfigs.
Actually the examples 9005 and 9006 should not normally parse,
but currently they are not stopped by the Aeson instances. -}
examplesAsConfigsParser :: Value -> Aeson.Parser [ConstitutionConfig]
examplesAsConfigsParser = withObject "toplevel" (.: "examples")

-- all these are actually unit tests (by using QuickCheck.once)
test_parseSchemaExamples :: Property
test_parseSchemaExamples =
  once $
    let res = parseEither examplesAsConfigsParser defaultConstitutionJSONSchema
     in counterexample (fromLeft "cannot happen, must be left then" res) $
          isRight res

tests :: TestTreeWithTestState
tests =
  testGroup'
    "Config"
    [ const $ testProperty "parseSchemaExamples" test_parseSchemaExamples
    , const $
        testGroup
          "Invalid zeroOrRange"
          [ rejects "missing min" "integer" "{\"max\": 10}"
          , rejects "missing max" "integer" "{\"min\": 1}"
          , rejects "fractional bound" "integer" "{\"min\": 1.5, \"max\": 10}"
          , rejects "negative range" "integer" "{\"min\": -20, \"max\": -10}"
          , rejects "range spanning zero" "integer" "{\"min\": -1, \"max\": 10}"
          , rejects "zero minimum" "integer" "{\"min\": 0, \"max\": 10}"
          , rejects "reversed bounds" "integer" "{\"min\": 10, \"max\": 1}"
          , rejects "extra bound" "integer" "{\"min\": 1, \"max\": 10, \"other\": 0}"
          , rejects "rational parameter" "unit_interval" "{\"min\": 1, \"max\": 10}"
          , rejects "any parameter" "any" "{\"min\": 1, \"max\": 10}"
          ]
    ]
  where
    rejects name paramType bounds = testCase name $ do
      let input =
            "{\"0\": {\"type\": \""
              <> paramType
              <> "\", \"predicates\": [{\"zeroOrRange\": "
              <> bounds
              <> "}]}}"
      assertBool "Expected config decoding to fail" $
        isLeft (Aeson.eitherDecode (BSL.pack input) :: Either String ConstitutionConfig)
