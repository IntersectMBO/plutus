{-# LANGUAGE TypeApplications #-}

module Spec.ContextDecoding where

import Codec.Serialise qualified as S
import Data.ByteString.Lazy qualified as BSL
import Data.Either (isLeft, isRight)
import Data.Maybe
import PlutusCore.Data
import PlutusCore.Value qualified as Value
import PlutusLedgerApi.V1 qualified as V1
import PlutusLedgerApi.V2 qualified as V2
import PlutusLedgerApi.V3 qualified as V3
import PlutusLedgerApi.V5 qualified as V5
import PlutusTx.IsData
import Test.Tasty
import Test.Tasty.HUnit

tests :: TestTree
tests = testGroup "context decoding" [test_v1Context, nativeValues]

nativeValues :: TestTree
nativeValues =
  testGroup
    "native values"
    [ testCase "empty native value roundtrips as V5 MintValue" $ do
        let native = V Value.empty
        (toData <$> fromData @V5.MintValue native) @?= Just native
        (toData <$> fromData @V5.MintValue (Map [])) @?= Nothing
        fromData @Integer native @?= Nothing
    , testCase "extended quantity header is normalized on output" $ do
        let prefix = [0xd9, 0x05, 0x79, 0xa1, 0x40, 0xa1, 0x40]
        case S.deserialiseOrFail (BSL.pack (prefix ++ [0x18, 1])) of
          Left err -> assertFailure (show err)
          Right (DataWithValues datum) -> S.serialise datum @?= BSL.pack (prefix ++ [1])
    , testCase "int128 boundaries and aggregated mint" $ do
        let limit = 2 ^ (127 :: Int) :: Integer
            nativeBytes q = BSL.pack [0xd9, 0x05, 0x79, 0xa1, 0x40, 0xa1, 0x40] <> S.serialise q
        mapM_
          ( \q -> case S.deserialiseOrFail @DataWithValues (nativeBytes q) of
              Left err -> assertFailure (show err)
              Right (DataWithValues d) -> (S.serialise . toData <$> fromData @V5.MintValue d) @?= Just (nativeBytes q)
          )
          [negate limit, 2 ^ (63 :: Int), limit - 1]
        mapM_
          (\q -> assertBool (show q) $ isLeft $ S.deserialiseOrFail @DataWithValues (nativeBytes q))
          [negate limit - 1, 0, limit]
    , testCase "both levels enforce ascending distinct keys" $ do
        let key x = [0x41, x]
            inner = [0xa1, 0x40, 1]
            decodeNative payload = S.deserialiseOrFail @DataWithValues (BSL.pack ([0xd9, 0x05, 0x79] ++ payload))
        mapM_
          ( \(x, y, valid) -> do
              isRight (decodeNative ([0xa2] ++ key x ++ inner ++ key y ++ inner)) @?= valid
              isRight (decodeNative ([0xa1, 0x40, 0xa2] ++ key x ++ [1] ++ key y ++ [1])) @?= valid
          )
          [(1, 2, True), (1, 1, False), (2, 1, False)]
        assertBool "empty inner map" $ isLeft (decodeNative [0xa1, 0x40, 0xa0])
    , testCase "key length limit applies to both levels" $ do
        let readValue bytes = isRight $ S.deserialiseOrFail @DataWithValues (BSL.pack ([0xd9, 0x05, 0x79, 0xa1] ++ bytes))
        mapM_
          ( \(n, valid) -> do
              let key = [0x58, n] ++ replicate (fromIntegral n) 0
              readValue (key ++ [0xa1, 0x40, 1]) @?= valid
              readValue ([0x40, 0xa1] ++ key ++ [1]) @?= valid
          )
          [(32, True), (33, False)]
    ]

test_v1Context :: TestTree
test_v1Context = testCase "v1context" $ do
  input <- BSL.readFile "test/Spec/v1-context-data"
  let (d :: Data) = S.deserialise input
  assertBool
    "can't parse as V1 context"
    (isJust $ fromBuiltinData @V1.ScriptContext (V1.BuiltinData d))
  -- Note, these should return Nothing and not throw
  assertBool
    "can parse as V2 context"
    (isNothing $ fromBuiltinData @V2.ScriptContext (V2.BuiltinData d))
  assertBool
    "can parse as V3 context"
    (isNothing $ fromBuiltinData @V3.ScriptContext (V3.BuiltinData d))
