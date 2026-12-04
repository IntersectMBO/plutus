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
import PlutusTx.Ratio qualified as Tx
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertBool, testCase, (@?=))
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
    , const test_anyOf
    ]

-- | Parsing of a parameter's predicates, as a plain array or as `anyOf` alternatives.
test_anyOf :: TestTree
test_anyOf =
  testGroup
    "anyOf"
    [ parsesTo
        "plain array is one alternative"
        (oneParam "integer" "[{\"minValue\": 1}, {\"maxValue\": 5}]")
        (ParamInteger (Predicates [[(MinValue, [1]), (MaxValue, [5])]]))
    , parsesTo
        "empty array is one empty alternative"
        (oneParam "integer" "[]")
        (ParamInteger (Predicates [[]]))
    , parsesTo
        "anyOf keeps the order of alternatives and sorts keys inside each"
        ( oneParam
            "integer"
            "{\"anyOf\": [[{\"minValue\": 0}, {\"maxValue\": 0}], [{\"maxValue\": 600}, {\"minValue\": 300}]], \"$comment\": \"c\"}"
        )
        ( ParamInteger
            (Predicates [[(MinValue, [0]), (MaxValue, [0])], [(MinValue, [300]), (MaxValue, [600])]])
        )
    , parsesTo
        "anyOf on a rational parameter"
        ( oneParam
            "unit_interval"
            "{\"anyOf\": [[{\"maxValue\": {\"numerator\": 0, \"denominator\": 1}}], [{\"minValue\": {\"numerator\": 1, \"denominator\": 10}}]]}"
        )
        (ParamRational (Predicates [[(MaxValue, [Tx.unsafeRatio 0 1])], [(MinValue, [Tx.unsafeRatio 1 10])]]))
    , parsesTo
        "anyOf on an optional parameter"
        "{\"0\": {\"type\": \"integer\", \"optional\": true, \"predicates\": {\"anyOf\": [[{\"maxValue\": 0}], [{\"minValue\": 5}]]}}}"
        (ParamMaybe (ParamInteger (Predicates [[(MaxValue, [0])], [(MinValue, [5])]])))
    , rejects "empty anyOf" (oneParam "integer" "{\"anyOf\": []}")
    , rejects "empty alternative" (oneParam "integer" "{\"anyOf\": [[{\"minValue\": 1}], []]}")
    , rejects "alternative that is not an array" (oneParam "integer" "{\"anyOf\": [{\"minValue\": 1}]}")
    , rejects "anyOf that is not an array" (oneParam "integer" "{\"anyOf\": {\"minValue\": 1}}")
    , rejects "object without anyOf" (oneParam "integer" "{}")
    , rejects
        "unknown key beside anyOf"
        (oneParam "integer" "{\"anyOf\": [[{\"minValue\": 1}]], \"allOf\": []}")
    , rejects
        "two predicate keys in one object"
        (oneParam "integer" "{\"anyOf\": [[{\"minValue\": 1, \"maxValue\": 2}]]}")
    , rejects "neither an array nor an object" (oneParam "integer" "5")
    , rejects
        "wrong value type inside an alternative"
        (oneParam "integer" "{\"anyOf\": [[{\"minValue\": {\"numerator\": 1, \"denominator\": 2}}]]}")
    ]
  where
    -- a config with a single parameter 0 of the given type and predicates
    oneParam :: String -> String -> String
    oneParam paramType predicates =
      "{\"0\": {\"type\": \"" <> paramType <> "\", \"predicates\": " <> predicates <> "}}"
    parsesTo name input expected =
      testCase name $
        Aeson.eitherDecode (BSL.pack input) @?= Right (ConstitutionConfig [(0, expected)])
    rejects name input =
      testCase name $
        assertBool "Expected config decoding to fail" $
          isLeft (Aeson.eitherDecode (BSL.pack input) :: Either String ConstitutionConfig)
