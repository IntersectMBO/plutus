{-# LANGUAGE TemplateHaskell #-}

module Main (main) where

import Cardano.Constitution.DataFilePaths (defaultConstitutionConfigFile)
import Cardano.Constitution.Validator.Sorted (defaultConstitutionCode)
import Cardano.Constitution.Validator.TestsCommon (runCekRes)
import Control.Monad (guard, when)
import Data.Aeson.THReader (readJSONFromFile)
import Data.Aeson.Types (parseEither)
import Data.List (tails)
import Data.Map.Strict qualified as Map
import Data.Maybe (isNothing)
import Data.Proxy (Proxy (..))
import Data.Ratio (denominator, numerator, (%))
import Data.Set qualified as Set
import Oracle
import PlutusCore.Data (Data (..))
import PlutusCore.MkPlc (mkConstant)
import PlutusLedgerApi.V3.ArbitraryContexts (mkFakeParameterChangeContext)
import PlutusTx qualified as Tx
import PlutusTx.Builtins (dataToBuiltinData)
import System.Environment (lookupEnv, setEnv)
import System.Exit (die)
import Test.Tasty
import Test.Tasty.Options (IsOption (..), OptionDescription (Option), safeRead)
import Test.Tasty.QuickCheck
import UntypedPlutusCore qualified as UPLC
import UntypedPlutusCore.Evaluation.Machine.Cek
  ( CekUserError (CekEvaluationFailure)
  , ErrorWithCause (..)
  , EvaluationError (OperationalError)
  )

newtype AcceptMultiplier = AcceptMultiplier Integer

instance IsOption AcceptMultiplier where
  defaultValue = AcceptMultiplier 10
  showDefaultValue (AcceptMultiplier n) = Just (show n)
  parseValue s = do
    n <- safeRead s
    guard (n > 0)
    pure (AcceptMultiplier n)
  optionName = pure "accept-multiplier"
  optionHelp = pure "Multiply the QuickCheck sample count for acceptance-only properties"

withAcceptBudget :: TestTree -> TestTree
withAcceptBudget tree = askOption $ \(AcceptMultiplier factor) ->
  let increase (QuickCheckTests n) =
        let requested = toInteger (max 0 n) * factor
         in QuickCheckTests (fromInteger (min requested (toInteger (maxBound :: Int))))
   in adjustOption increase tree

main :: IO ()
main = do
  config <-
    either die pure $ parseEither fieldsByTag $$(readJSONFromFile defaultConstitutionConfigFile)
  samples <- lookupEnv "TASTY_QUICKCHECK_TESTS"
  when (isNothing samples) $ setEnv "TASTY_QUICKCHECK_TESTS" "300"
  let tagTests (tag, fields) = testGroup ("tag " ++ show tag) (map (fieldTests tag fields) fields)
      unlisted = testProperty "reject proposals with an unlisted parameter tag" $
        forAll (unlistedTag config) $
          \tag -> verdict (Map.singleton tag (I 0)) False
      options = includingOptions [Option (Proxy :: Proxy AcceptMultiplier)]
  defaultMainWithIngredients (options : defaultIngredients) $
    testGroup
      "Config guardrails"
      (map tagTests (Map.toAscList config) ++ [unlisted, multiParameterTests config])

-- Draw a tag the config does not list. A uniform draw almost never hits the gaps between
-- configured tags or the tags just past the last one, so each of those gets its own share.
unlistedTag :: Map.Map Integer [Field] -> Gen Integer
unlistedTag config =
  oneof $
    [elements gaps | not (null gaps)]
      ++ [ chooseInteger (maxTag + 1, maxTag + 16)
         , chooseInteger (0, maxTag + 100000) `suchThat` (`Map.notMember` config)
         ]
  where
    maxTag = fst (Map.findMax config)
    gaps = [tag | tag <- [0 .. maxTag], Map.notMember tag config]

-- Pass exactly one proposed change, using valid siblings for a list-valued parameter.
fieldTests :: Integer -> [Field] -> Field -> TestTree
fieldTests tag fields target = testGroup (fieldName target) (numeric ++ unset)
  where
    check value expected =
      let assemble f = if position f == position target then value else validSibling f
          proposal = parameterValue fields (map assemble fields)
       in verdict (Map.singleton tag proposal) expected
    numeric = case kind target of
      Unrestricted ->
        [ withAcceptBudget $ testProperty "unrestricted value accepted" $ forAll costModel $ \v -> check (wrap target v) True
        ]
      k ->
        map (checkRegion k) (regions target)
          ++ [ testProperty "values adjacent to each guardrail" $
                 once $
                   conjoin (map checkNumber adjacentValues)
             ]
    adjacentValues = Set.toList (Set.fromList (concatMap neighbours (cuts target)))
    neighbours n =
      let step = if kind target == IntegralValue then 1 else 1 % (65536 * denominator n)
       in [n - step, n + step]
    unset = [testProperty "unset accepted" (once (check (Constr 1 []) True)) | optional target]

    checkNumber n =
      counterexample ("proposed " ++ show n) $
        check (wrap target (encodeNumber (kind target) n)) (accepts target n)

    checkRegion k region
      | accepted = withAcceptBudget $ askOption $ \(QuickCheckTests n) -> regionTest (max 300 (toInteger n))
      | otherwise = regionTest 300
      where
        accepted = accepts target (representative k region)
        name = (if accepted then "accept " else "reject ") ++ regionName region
        regionTest :: Integer -> TestTree
        regionTest exhaustiveLimit = case region of
          Point n -> testProperty name $ once (checkNumber n)
          Open (Just lo) (Just hi)
            | k == IntegralValue
            , let count = ceiling hi - floor lo - 1
            , count <= exhaustiveLimit ->
                testProperty (name ++ " (all " ++ show count ++ " integers)") $
                  once $
                    conjoin [checkNumber (fromInteger n) | n <- [floor lo + 1 .. ceiling hi - 1]]
          Open lo hi -> testProperty name $ forAll (sampleRegion k region) $ \n ->
            counterexample "Sample outside the selected interval" (maybe True (< n) lo && maybe True (> n) hi)
              .&&. checkNumber n

-- Cost models have no numeric guardrail. Vary coefficients in a V1 cost-model map.
costModel :: Gen Data
costModel = do
  coefficients <- vectorOf 166 (chooseInteger (0, 1000000))
  pure (Map [(I 0, List (map I coefficients))])

parameterValue :: [Field] -> [Data] -> Data
parameterValue [f] [v] | isNothing (position f) = v
parameterValue _ vs = List vs

-- For a rejected list-valued change, vary one component outside its rules and
-- keep all other components valid. An unrestricted field has no rejected value.
parameterGenerator :: [Field] -> Maybe Field -> Maybe (Gen Data)
parameterGenerator fields invalid = do
  generators <- traverse fieldGenerator fields
  pure (parameterValue fields <$> sequence generators)
  where
    fieldGenerator f = case numeric ++ unset of
      [] -> Nothing
      choices -> Just (oneof choices)
      where
        valid = maybe True ((/= position f) . position) invalid
        unset = [pure (Constr 1 []) | valid, optional f]
        numeric = case kind f of
          Unrestricted -> [wrap f <$> costModel | valid]
          k ->
            [ wrap f . encodeNumber k <$> sampleRegion k region
            | region <- regions f
            , accepts f (representative k region) == valid
            ]

multiParameterTests :: Map.Map Integer [Field] -> TestTree
multiParameterTests config =
  testGroup "Multi-parameter proposals" $
    if null pairs
      then []
      else
        [ withAcceptBudget $
            testProperty "accept a set of valid changes" $
              forAll (subset 2 allowed >>= traverse draw) $
                \updates -> verdict (Map.fromList updates) True
        , testProperty ("check all " ++ show (length pairs) ++ " parameter pairs") $
            once $
              conjoin [pairProperty pair | pair <- pairs]
        , testProperty "random pairs accept both valid changes and reject any violation" $
            forAllBlind (elements pairs) pairProperty
        ]
          ++ [ testProperty "reject a violation between valid changes" $
                 forAll (elements middle >>= drawMiddle) $ \(valid, (tag, bad)) ->
                   verdict valid True .&&. verdict (Map.insert tag bad valid) False
             | not (null middle)
             ]
  where
    allowed = [(tag, gen) | (tag, fs) <- Map.toAscList config, Just gen <- [parameterGenerator fs Nothing]]
    rejected = Map.mapMaybe invalidGenerator config
    invalidGenerator fs = case [gen | f <- fs, Just gen <- [parameterGenerator fs (Just f)]] of
      [] -> Nothing
      gens -> Just (oneof gens)
    pairs = [(a, b) | a : rest <- tails allowed, b <- rest]

    -- Check each invalid replacement against the very same passing pair.
    pairProperty (a, b) = forAll (alternatives a) $ \(ta, goodA, badA) ->
      forAll (alternatives b) $ \(tb, goodB, badB) ->
        let check x y expected =
              let proposal = Map.fromList [(ta, x), (tb, y)]
               in counterexample ("Proposal " ++ show proposal) (verdict proposal expected)
         in conjoin $
              [check goodA goodB True]
                ++ [check x goodB False | Just x <- [badA]]
                ++ [check goodA y False | Just y <- [badB]]
                ++ [check x y False | Just x <- [badA], Just y <- [badB]]
    alternatives (tag, good) = (,,) tag <$> good <*> sequenceA (Map.lookup tag rejected)

    middle =
      [ (bad, lowerTags, higherTags)
      | bad@(tag, _) <- Map.toList rejected
      , let lowerTags = filter ((< tag) . fst) allowed
      , let higherTags = filter ((> tag) . fst) allowed
      , not (null lowerTags)
      , not (null higherTags)
      ]
    drawMiddle (bad, lowerTags, higherTags) = do
      left <- subset 1 lowerTags
      right <- subset 1 higherTags
      valid <- traverse draw (left ++ right)
      (,) (Map.fromList valid) <$> draw bad

    subset minimumSize xs = do
      size <- chooseInt (minimumSize, length xs)
      take size <$> shuffle xs
    draw (tag, gen) = (,) tag <$> gen

regionName :: Region -> String
regionName (Point n) = showNumber n
regionName (Open lo hi) = "(" ++ maybe "-inf" showNumber lo ++ ", " ++ maybe "+inf" showNumber hi ++ ")"

showNumber :: Rational -> String
showNumber n
  | denominator n == 1 = show (numerator n)
  | otherwise = show (numerator n) ++ "/" ++ show (denominator n)

wrap :: Field -> Data -> Data
wrap f v = if optional f then Constr 0 [v] else v

encodeNumber :: Kind -> Rational -> Data
encodeNumber IntegralValue n = I (numerator n)
encodeNumber RationalValue n = List [I (numerator n), I (denominator n)]
encodeNumber Unrestricted _ = error "Unrestricted fields have no numeric encoding"

validSibling :: Field -> Data
validSibling f
  | optional f = Constr 1 []
  | kind f == Unrestricted = Map []
  | otherwise = case filter (accepts f) (map (representative (kind f)) (regions f)) of
      n : _ -> encodeNumber (kind f) n
      [] -> error ("No accepted sibling value for " ++ fieldName f)

verdict :: Map.Map Integer Data -> Bool -> Property
verdict changes expected =
  let ctx = mkFakeParameterChangeContext (Map.toAscList (Map.map dataToBuiltinData changes))
      argument = mkConstant () (Tx.toData ctx)
   in case runCekRes (UPLC.Apply () validatorTerm argument) of
        Right term ->
          counterexample "Validator returned a non-unit value" (term == mkConstant () ())
            .&&. (True === expected)
        Left (ErrorWithCause (OperationalError CekEvaluationFailure) _) -> False === expected
        Left err -> counterexample ("Unexpected CEK error: " ++ show err) False

validatorTerm :: UPLC.Term UPLC.NamedDeBruijn UPLC.DefaultUni UPLC.DefaultFun ()
validatorTerm = UPLC._progTerm (Tx.getPlcNoAnn defaultConstitutionCode)
