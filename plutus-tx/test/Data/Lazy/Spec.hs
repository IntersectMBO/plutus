{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE TypeApplications #-}

-- | Tests for the lazy off-chain versions of functions on data-backed lists and maps.
module Data.Lazy.Spec (lazyDataTests) where

import Control.Exception (ErrorCall (..), evaluate, try)
import Hedgehog (Gen, Property, forAll, property, (===))
import Hedgehog.Gen qualified as Gen
import Hedgehog.Range qualified as Range
import PlutusTx.Builtins.Internal (BuiltinList (..), BuiltinPair (..))
import PlutusTx.Data.AssocMap qualified as Map
import PlutusTx.Data.AssocMap.Lazy qualified as Map.Lazy
import PlutusTx.Data.List qualified as List
import PlutusTx.Data.List.Lazy qualified as List.Lazy
import PlutusTx.IsData.Class (toData)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, testCase, (@?=))
import Test.Tasty.Hedgehog (testPropertyNamed)
import Prelude

lazyDataTests :: TestTree
lazyDataTests =
  testGroup
    "Lazy data-backed lists and maps"
    [ testGroup
        "same result as the strict version"
        [ testPropertyNamed "List.fromSOP" "prop_fromSOP" prop_fromSOP
        , testPropertyNamed "List.concat" "prop_concat" prop_concat
        , testPropertyNamed "Map.unsafeFromSOPList" "prop_unsafeFromSOPList" prop_unsafeFromSOPList
        ]
    , testGroup
        "only evaluates what is needed"
        [ testCase "List.fromSOP: list" $ doesNotThrow (List.Lazy.fromSOP @Integer bottom)
        , testCase "List.fromSOP: element" $
            listLength (List.Lazy.fromSOP @Integer [1, bottom, 3]) @?= 3
        , testCase "List.fromSOP: tail" $ List.head (List.Lazy.fromSOP @Integer (1 : bottom)) @?= 1
        , testCase "List.concat: element" $
            listLength (List.Lazy.concat [ints [1, bottom], ints [3]]) @?= 3
        , testCase "List.concat: later lists" $
            List.head (List.Lazy.concat (ints [1] : bottom)) @?= 1
        , testCase "Map.unsafeFromSOPList: list" $
            doesNotThrow (Map.Lazy.unsafeFromSOPList @Integer @Integer bottom)
        , testCase "Map.unsafeFromSOPList: key and value" $
            mapLength (Map.Lazy.unsafeFromSOPList @Integer @Integer [(bottom, 1), (2, bottom)]) @?= 2
        , testCase "Map.unsafeFromSOPList: tail" $
            Map.lookup 1 (Map.Lazy.unsafeFromSOPList @Integer @Integer ((1, 10) : bottom)) @?= Just 10
        ]
    , testGroup
        "the strict versions evaluate everything"
        [ testCase "List.fromSOP" $ throws (List.fromSOP @Integer [1, bottom])
        , testCase "Map.unsafeFromSOPList" $
            throws (Map.unsafeFromSOPList @Integer @Integer [(1, bottom)])
        ]
    ]
  where
    ints = List.Lazy.fromSOP @Integer

prop_fromSOP :: Property
prop_fromSOP = property $ do
  xs <- forAll genIntegers
  toData (List.Lazy.fromSOP xs) === toData (List.fromSOP xs)

prop_concat :: Property
prop_concat = property $ do
  xss <- forAll $ Gen.list (Range.linear 0 5) genIntegers
  toData (List.Lazy.concat (map List.Lazy.fromSOP xss)) === toData (foldMap List.fromSOP xss)

prop_unsafeFromSOPList :: Property
prop_unsafeFromSOPList = property $ do
  -- May contain duplicate keys, which both versions should keep
  kvs <- forAll $ zip <$> genIntegers <*> genIntegers
  toData (Map.Lazy.unsafeFromSOPList kvs) === toData (Map.unsafeFromSOPList kvs)

genIntegers :: Gen [Integer]
genIntegers = Gen.list (Range.linear 0 10) (Gen.integral (Range.linearFrom 0 (-5) 5))

listLength :: List.List a -> Int
listLength l = case List.toBuiltinList l of BuiltinList ds -> length ds

-- | The number of entries, evaluating the pairs but not the keys and values.
mapLength :: Map.Map k a -> Int
mapLength m = case Map.toBuiltinList m of
  BuiltinList kvs -> length [() | BuiltinPair (_, _) <- kvs]

bottom :: a
bottom = error "forced"

doesNotThrow :: a -> Assertion
doesNotThrow a = evaluate a >> pure ()

throws :: a -> Assertion
throws a = do
  res <- try (evaluate a)
  either (\(ErrorCall msg) -> Left msg) (const (Right ())) res @?= Left "forced"
