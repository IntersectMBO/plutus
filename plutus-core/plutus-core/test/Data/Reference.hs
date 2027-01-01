{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE LambdaCase #-}

{-| The CBOR decoder of 'Data' as it was up to version 1.73 of @plutus-core@, which the chain has
been validated with. "Data.Agreement" tests the current ones against it.

This is a specification that can be run. It must not be optimised, and it must only change if the
format of 'Data' itself does. -}
module Data.Reference (decodeData) where

import PlutusCore.Data (Data (..))

import Codec.CBOR.Decoding (Decoder)
import Codec.CBOR.Decoding qualified as CBOR
import Codec.CBOR.Magic qualified as CBOR
import Control.Monad (unless)
import Data.ByteString qualified as BS
import Data.ByteString.Lazy qualified as BSL

decodeData :: Decoder s Data
decodeData =
  CBOR.peekTokenType >>= \case
    CBOR.TypeUInt -> I <$> CBOR.decodeInteger
    CBOR.TypeUInt64 -> I <$> CBOR.decodeInteger
    CBOR.TypeNInt -> I <$> CBOR.decodeInteger
    CBOR.TypeNInt64 -> I <$> CBOR.decodeInteger
    CBOR.TypeInteger -> I <$> decodeBoundedBigInteger
    CBOR.TypeBytes -> B <$> decodeBoundedBytes
    CBOR.TypeBytesIndef -> B . BSL.toStrict <$> decodeBoundedBytesIndef
    CBOR.TypeListLen -> List <$> decodeListOf decodeData
    CBOR.TypeListLen64 -> List <$> decodeListOf decodeData
    CBOR.TypeListLenIndef -> List <$> decodeListOf decodeData
    CBOR.TypeMapLen -> decodeMap
    CBOR.TypeMapLen64 -> decodeMap
    CBOR.TypeMapLenIndef -> decodeMap
    CBOR.TypeTag -> decodeConstr
    CBOR.TypeTag64 -> decodeConstr
    t -> fail ("Unrecognized value of type " ++ show t)

decodeBoundedBigInteger :: Decoder s Integer
decodeBoundedBigInteger = do
  tag <- CBOR.decodeTag
  bs <-
    CBOR.peekTokenType >>= \case
      CBOR.TypeBytes -> decodeBoundedBytes
      CBOR.TypeBytesIndef -> BSL.toStrict <$> decodeBoundedBytesIndef
      t -> fail ("Bignum must contain a byte string, got: " ++ show t)
  case tag of
    2 -> pure $ CBOR.uintegerFromBytes bs
    3 -> pure $ CBOR.nintegerFromBytes bs
    t -> fail ("Bignum tag must be one of 2 or 3, got: " ++ show t)

decodeBoundedBytesIndef :: Decoder s BSL.ByteString
decodeBoundedBytesIndef = CBOR.decodeBytesIndef >> go []
  where
    go acc = do
      stop <- CBOR.decodeBreakOr
      if stop
        then return $! BSL.fromChunks (reverse acc)
        else do
          !bs <- decodeBoundedBytes
          go (bs : acc)

-- See Note [The 64-byte limit] in "PlutusCore.Data".
decodeBoundedBytes :: Decoder s BS.ByteString
decodeBoundedBytes = do
  b <- CBOR.decodeBytes
  unless (BS.length b <= 64) $ fail "ByteString exceeds 64 bytes"
  pure b

decodeListOf :: Decoder s x -> Decoder s [x]
decodeListOf decoder = CBOR.decodeListLenOrIndef >>= decodeItems decoder

decodeMap :: Decoder s Data
decodeMap = Map <$> (CBOR.decodeMapLenOrIndef >>= decodeItems ((,) <$> decodeData <*> decodeData))

-- | The items of a list or map, given their number if it's known.
decodeItems :: Decoder s x -> Maybe Int -> Decoder s [x]
decodeItems decoder = \case
  Nothing -> CBOR.decodeSequenceLenIndef (flip (:)) [] reverse decoder
  Just n -> CBOR.decodeSequenceLenN (flip (:)) [] reverse n decoder

decodeConstr :: Decoder s Data
decodeConstr =
  CBOR.decodeTag64 >>= \case
    102 -> do
      len <- CBOR.decodeListLenOrIndef
      i <- CBOR.decodeWord64
      args <- decodeListOf decodeData
      case len of
        Nothing -> do
          done <- CBOR.decodeBreakOr
          unless done $ fail "Expected exactly two elements"
        Just n -> unless (n == 2) $ fail "Expected exactly two elements"
      pure $ Constr (fromIntegral i) args
    t
      | 121 <= t && t < 128 -> Constr (fromIntegral t - 121) <$> decodeListOf decodeData
      | 1280 <= t && t < 1401 -> Constr ((fromIntegral t - 1280) + 7) <$> decodeListOf decodeData
      | otherwise -> fail ("Unrecognized tag " ++ show t)
