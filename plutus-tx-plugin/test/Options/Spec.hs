-- editorconfig-checker-disable-file
{-# LANGUAGE OverloadedStrings #-}

module Options.Spec where

import Options.VariantA qualified as A
import Options.VariantG qualified as G
import PlutusTx.Code (getPlcNoAnn)
import PlutusTx.Eval (evalResult, evaluateCompiledCode')
import PlutusTx.Options
  ( parsePluginOptions
  , posBuiltinSemanticsVariant
  , posForceTimings
  , posPlcTargetVersion
  )

import Control.Lens (view)
import Data.ByteString qualified as BS
import Data.Either (isLeft)
import Data.Either.Validation (Validation (..))
import Data.Text qualified as Text
import PlutusCore.Default (BuiltinSemanticsVariant (DefaultFunSemanticsVariantG), someValue)
import PlutusCore.Evaluation.Machine.ExBudgetingDefaults (defaultCekParametersForVariant)
import PlutusCore.Version (plcVersion120)
import Test.Tasty.Extras (TestNested, embed, nestedGoldenVsTextM, testNested)
import Test.Tasty.HUnit (assertBool, testCase, (@?=))
import UntypedPlutusCore qualified as UPLC

tests :: TestNested
tests =
  testNested
    "Options"
    [ embed $
        testCase "default target is 1.2.0" $
          case parsePluginOptions [] of
            Success opts -> view posPlcTargetVersion opts @?= plcVersion120
            Failure errs -> error $ show errs
    , embed $
        testCase "default builtin semantics variant is G" $
          case parsePluginOptions [] of
            Success opts -> view posBuiltinSemanticsVariant opts @?= DefaultFunSemanticsVariantG
            Failure errs -> error $ show errs
    , embed $
        testCase "variant A folds an out-of-range byte modulo 256" $
          UPLC._progTerm (getPlcNoAnn A.outOfRangeCons) @?= UPLC.Constant () (someValue (BS.singleton 0))
    , embed $
        testCase "variant G preserves failure for an out-of-range byte" $ do
          let params = defaultCekParametersForVariant DefaultFunSemanticsVariantG
          assertBool "expected evaluation to fail" $
            isLeft (evalResult (evaluateCompiledCode' params G.outOfRangeCons))
    , testParseErrorGolden "invalidVariant" ["builtin-semantics-variant=Z"]
    , testParseErrorGolden "plcParserOptionMalformed" ["target-version=notaversion"]
    , testParseErrorGolden "readOptionMalformed" ["context-level=abc"]
    , testParseErrorGolden "fromReadOptionMalformed" ["verbosity=abc"]
    , testForcingOption "forcing disabled by default" [] False
    , testForcingOption "enable timing forcing" ["force-timings"] True
    , testForcingOption "disable timing forcing explicitly" ["force-timings", "no-force-timings"] False
    ]

-- | Check the parsed value of @force-timings@.
testForcingOption :: String -> [String] -> Bool -> TestNested
testForcingOption name options expected = embed $
  testCase name $
    case parsePluginOptions options of
      Success parsed -> view posForceTimings parsed @?= expected
      Failure errors -> error (show errors)

testParseErrorGolden :: String -> [String] -> TestNested
testParseErrorGolden name opts =
  nestedGoldenVsTextM name "" $
    case parsePluginOptions opts of
      Success _ -> error "Expected parse failure, but parsing succeeded"
      Failure errs -> pure $ Text.pack (show errs)
