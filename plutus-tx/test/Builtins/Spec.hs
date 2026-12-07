{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE TypeApplications #-}

module Builtins.Spec (builtinsTests) where

import Control.Exception (ErrorCall)
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.ByteString.Char8 qualified as C8
import Data.Either (isLeft)
import Data.String (fromString)
import PlutusCore.Arrays (maximumIndexCount)
import PlutusCore.Test (pureTry)
import PlutusCore.Value (Value)
import PlutusCore.Value qualified as Value
import PlutusTx.Builtins.Internal qualified as BI

import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertBool, testCase, (@?=))
import Prelude

-- The wrappers must fail exactly where the on-chain builtins fail: arguments outside the
-- builtin's domain, including integers that do not fit in a machine 'Int', are errors rather
-- than wrap-around conversions.
builtinsTests :: TestTree
builtinsTests = testGroup "Builtins" [arrayTests, byteStringTests, integerTests, valueTests]

arrayTests :: TestTree
arrayTests =
  testGroup
    "Array"
    [ testGroup
        "indexArray"
        [ testCase "in-range index" $ BI.indexArray arr 2 @?= 30
        , testCase "negative index fails" $ throwsErrorCall (BI.indexArray arr (-1))
        , testCase "index equal to length fails" $ throwsErrorCall (BI.indexArray arr 3)
        , testCase "index exceeding maxBound::Int fails" $
            throwsErrorCall (BI.indexArray arr (2 ^ (64 :: Int) + 2))
        ]
    , testGroup
        "multiIndexArray"
        [ testCase "in-order with duplicates" $
            unList (BI.multiIndexArray arr (BI.BuiltinList [2, 0, 0, 1])) @?= [30, 10, 10, 20]
        , testCase "negative index fails" $
            throwsErrorCall (BI.multiIndexArray arr (BI.BuiltinList [-1]))
        , testCase "index into an empty array fails" $
            let emptyArray :: BI.BuiltinArray BI.BuiltinInteger
                emptyArray = BI.listToArray (BI.BuiltinList [])
             in throwsErrorCall (BI.multiIndexArray emptyArray (BI.BuiltinList [0]))
        , testCase "index exceeding maxBound::Int fails" $
            throwsErrorCall (BI.multiIndexArray arr (BI.BuiltinList [2 ^ (64 :: Int) + 2]))
        , testCase "out-of-bounds index fails even if the result is not fully demanded" $
            throwsErrorCall
              ( case unList (BI.multiIndexArray arr (BI.BuiltinList [0, 3])) of
                  x : _ -> x
                  [] -> 0
              )
        , testCase "more indices than maximumIndexCount fails" $
            throwsErrorCall
              (BI.multiIndexArray arr (BI.BuiltinList (replicate (maximumIndexCount + 1) 0)))
        ]
    ]
  where
    arr :: BI.BuiltinArray BI.BuiltinInteger
    arr = BI.listToArray (BI.BuiltinList [10, 20, 30])

    unList :: BI.BuiltinList a -> [a]
    unList (BI.BuiltinList xs) = xs

byteStringTests :: TestTree
byteStringTests =
  testGroup
    "ByteString"
    [ testGroup
        "consByteString"
        [ testCase "in-range byte" $ unBS (BI.consByteString 65 abc) @?= C8.pack "Aabc"
        , testCase "byte above 255 fails" $ throwsErrorCall (BI.consByteString 256 abc)
        , testCase "negative byte fails" $ throwsErrorCall (BI.consByteString (-1) abc)
        ]
    , testGroup
        "indexByteString"
        [ testCase "in-range index" $ BI.indexByteString abc 2 @?= 99
        , testCase "index equal to length fails" $ throwsErrorCall (BI.indexByteString abc 3)
        , testCase "negative index fails" $ throwsErrorCall (BI.indexByteString abc (-1))
        , testCase "index exceeding maxBound::Int fails" $
            throwsErrorCall (BI.indexByteString abc (2 ^ (64 :: Int) + 2))
        ]
    , testGroup
        "sliceByteString"
        [ testCase "in-range slice" $ unBS (BI.sliceByteString 1 2 abc) @?= C8.pack "bc"
        , testCase "negative start clamps" $ unBS (BI.sliceByteString (-5) 2 abc) @?= C8.pack "ab"
        , testCase "overlong length clamps" $ unBS (BI.sliceByteString 1 100 abc) @?= C8.pack "bc"
        , testCase "start exceeding maxBound::Int fails" $
            throwsErrorCall (BI.sliceByteString (2 ^ (64 :: Int)) 2 abc)
        , testCase "length exceeding maxBound::Int fails" $
            throwsErrorCall (BI.sliceByteString 0 (2 ^ (64 :: Int)) abc)
        ]
    , testGroup
        "readBit"
        [ testCase "in-range bit index" $ BI.readBit abc 0 @?= True
        , testCase "bit index equal to bit length fails" $ throwsErrorCall (BI.readBit abc 24)
        , testCase "negative bit index fails" $ throwsErrorCall (BI.readBit abc (-1))
        , testCase "bit index exceeding maxBound::Int fails" $
            throwsErrorCall (BI.readBit abc (2 ^ (64 :: Int)))
        ]
    , testGroup
        "replicateByte"
        [ testCase "in-range byte" $ unBS (BI.replicateByte 3 65) @?= C8.pack "AAA"
        , testCase "byte above 255 fails" $ throwsErrorCall (BI.replicateByte 3 256)
        , testCase "negative byte fails" $ throwsErrorCall (BI.replicateByte 3 (-1))
        , testCase "negative count fails" $ throwsErrorCall (BI.replicateByte (-1) 65)
        ]
    , testGroup
        "shiftByteString"
        [ testCase "shift by zero is identity" $ unBS (BI.shiftByteString abc 0) @?= C8.pack "abc"
        , testCase "overlong shift zeroes the bytestring" $
            unBS (BI.shiftByteString abc 100) @?= C8.pack "\0\0\0"
        , testCase "amount exceeding maxBound::Int fails" $
            throwsErrorCall (BI.shiftByteString abc (2 ^ (64 :: Int)))
        , testCase "amount below minBound::Int fails" $
            throwsErrorCall (BI.shiftByteString abc (-(2 ^ (64 :: Int))))
        ]
    , testGroup
        "rotateByteString"
        [ testCase "rotation by zero is identity" $ unBS (BI.rotateByteString abc 0) @?= C8.pack "abc"
        , testCase "rotation by the bit length is identity" $
            unBS (BI.rotateByteString abc 24) @?= C8.pack "abc"
        , testCase "amount exceeding maxBound::Int fails" $
            throwsErrorCall (BI.rotateByteString abc (2 ^ (64 :: Int)))
        ]
    ]
  where
    abc :: BI.BuiltinByteString
    abc = BI.BuiltinByteString (C8.pack "abc")

    unBS :: BI.BuiltinByteString -> C8.ByteString
    unBS (BI.BuiltinByteString bs) = bs

integerTests :: TestTree
integerTests =
  testGroup
    "Integer"
    [ testGroup
        "caseInteger"
        [ testCase "in-range scrutinee" $ BI.caseInteger 1 [10 :: Integer, 20, 30] @?= 20
        , testCase "scrutinee equal to branch count fails" $
            throwsErrorCall (BI.caseInteger 3 [10 :: Integer, 20, 30])
        , testCase "negative scrutinee fails" $
            throwsErrorCall (BI.caseInteger (-1) [10 :: Integer, 20, 30])
        , testCase "scrutinee exceeding maxBound::Int fails" $
            throwsErrorCall (BI.caseInteger (2 ^ (64 :: Int) + 1) [10 :: Integer, 20, 30])
        ]
    ]

-- The Haskell implementations of the CIP-0168 builtins must agree with the on-chain
-- builtins: `keepPolicies` and `dropPolicies` accept a list of exactly
-- 'Value.policyFilterMaxIds' ids and fail on a longer one, repeated ids and ids longer than
-- a policy id included.
valueTests :: TestTree
valueTests =
  testGroup
    "Value"
    [ testCase "policies are ascending, lovelace included" $
        policies mixed @?= ["", "aaa", "bbb"]
    , testCase "assetCount counts (currency, token) pairs" $
        BI.assetCount mixed @?= 5
    , testGroup
        "keepPolicies"
        [ testCase "keeps the listed policies with their tokens" $
            unValue (BI.keepPolicies (ids ["bbb", "absent"]) mixed)
              @?= fromTriples [("bbb", "t1", 1), ("bbb", "t2", 3)]
        , testCase "accepts a list at the id bound" $
            unValue (BI.keepPolicies (absentIds Value.policyFilterMaxIds) mixed) @?= Value.empty
        , testCase "fails on a list above the id bound" $
            throwsErrorCall (BI.keepPolicies (absentIds (Value.policyFilterMaxIds + 1)) mixed)
        , testCase "repeated ids count toward the bound" $ do
            unValue (BI.keepPolicies (atBound "aaa") mixed)
              @?= fromTriples [("aaa", "t1", 2), ("aaa", "t2", -7)]
            throwsErrorCall (BI.keepPolicies (overBound "aaa") mixed)
        , testCase "over-long ids count toward the bound" $ do
            unValue (BI.keepPolicies (atBound overLong) mixed) @?= Value.empty
            throwsErrorCall (BI.keepPolicies (overBound overLong) mixed)
        ]
    , testGroup
        "dropPolicies"
        [ testCase "drops the listed policies with their tokens" $
            unValue (BI.dropPolicies (ids ["", "aaa", "absent"]) mixed)
              @?= fromTriples [("bbb", "t1", 1), ("bbb", "t2", 3)]
        , testCase "accepts a list at the id bound" $
            unValue (BI.dropPolicies (absentIds Value.policyFilterMaxIds) mixed) @?= unValue mixed
        , testCase "fails on a list above the id bound" $
            throwsErrorCall (BI.dropPolicies (absentIds (Value.policyFilterMaxIds + 1)) mixed)
        , testCase "repeated ids count toward the bound" $ do
            unValue (BI.dropPolicies (atBound "aaa") mixed)
              @?= fromTriples [("", "", 2000000), ("bbb", "t1", 1), ("bbb", "t2", 3)]
            throwsErrorCall (BI.dropPolicies (overBound "aaa") mixed)
        , testCase "over-long ids count toward the bound" $ do
            unValue (BI.dropPolicies (atBound overLong) mixed) @?= unValue mixed
            throwsErrorCall (BI.dropPolicies (overBound overLong) mixed)
        ]
    , testCase "keepPolicies and dropPolicies partition the Value" $
        let ps = ids ["", "bbb"]
         in unValue (BI.unionValue (BI.keepPolicies ps mixed) (BI.dropPolicies ps mixed))
              @?= unValue mixed
    ]
  where
    mixed :: BI.BuiltinValue
    mixed =
      BI.BuiltinValue $
        fromTriples
          [ ("bbb", "t1", 1)
          , ("", "", 2000000)
          , ("aaa", "t1", 2)
          , ("bbb", "t2", 3)
          , ("aaa", "t2", -7)
          ]

    policies :: BI.BuiltinValue -> [ByteString]
    policies v = case BI.policies v of BI.BuiltinList xs -> [b | BI.BuiltinByteString b <- xs]

    unValue :: BI.BuiltinValue -> Value
    unValue (BI.BuiltinValue v) = v

    ids :: [ByteString] -> BI.BuiltinList BI.BuiltinByteString
    ids = BI.BuiltinList . map BI.BuiltinByteString

    absentIds :: Int -> BI.BuiltinList BI.BuiltinByteString
    absentIds n = ids [fromString ("absent" <> show i) | i <- [1 .. n]]

    atBound, overBound :: ByteString -> BI.BuiltinList BI.BuiltinByteString
    atBound = ids . replicate Value.policyFilterMaxIds
    overBound = ids . replicate (Value.policyFilterMaxIds + 1)

    overLong :: ByteString
    overLong = BS.replicate (Value.maxKeyLen + 1) 0

    -- Build a `Value` from @(currency, token, quantity)@ triples with the off-chain `insertCoin`.
    fromTriples :: [(ByteString, ByteString, Integer)] -> Value
    fromTriples = go (BI.BuiltinValue Value.empty)
      where
        go (BI.BuiltinValue v) [] = v
        go acc ((c, t, q) : rest) =
          go (BI.insertCoin (BI.BuiltinByteString c) (BI.BuiltinByteString t) q acc) rest

throwsErrorCall :: a -> Assertion
throwsErrorCall x =
  assertBool "expected the evaluation to fail" (isLeft (pureTry @ErrorCall x))
