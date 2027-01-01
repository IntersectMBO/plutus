{-| The runtime representation of the Agda bytes and bytestrings defined in
@Builtin.Binary@ and @Builtin.ByteString.Base@, and conversions to and from
Haskell bytestrings.

The bytestring builtins are implemented in Agda, and the compiled code runs
those implementations on this representation (a list of bytes, each eight
bits). Haskell bytestrings are only used at the boundaries: in the terms that
are passed between Haskell and Agda (see "FFI.Constant"), by costing, and by the
builtins that are still postulated (hashes, signatures, encoding, serialisation,
BLS, Value). -}
module FFI.ByteString
  ( Byte (..)
  , ByteString (..)
  , toHS
  , fromHS
  ) where

import Data.Bits (testBit)
import Data.ByteString qualified as BS
import Data.Vector.Strict (Vector)
import Data.Vector.Strict qualified as Vector
import Data.Word (Word8)

-- | Agda's @Byte@; the first field is the least significant bit.
data Byte = Byte !Bool !Bool !Bool !Bool !Bool !Bool !Bool !Bool
  deriving stock (Eq, Show)

-- | Agda's @ByteString@.
data ByteString = BSNil | BSCons Byte ByteString
  deriving stock (Eq, Show)

byteToWord8 :: Byte -> Word8
byteToWord8 (Byte b1 b2 b3 b4 b5 b6 b7 b8) =
  foldr (\b acc -> 2 * acc + if b then 1 else 0) 0 [b1, b2, b3, b4, b5, b6, b7, b8]

word8ToByte :: Word8 -> Byte
word8ToByte w = allBytes Vector.! fromIntegral w

{-| The representations of all 256 bytes, in order. Sharing them makes 'fromHS'
much faster on long bytestrings than building the eight bits of every byte. -}
allBytes :: Vector Byte
allBytes = Vector.fromList (map toByte [minBound .. maxBound])
  where
    toByte :: Word8 -> Byte
    toByte w = Byte (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) (t 7)
      where
        t = testBit w
{-# NOINLINE allBytes #-}

toHS :: ByteString -> BS.ByteString
toHS = BS.pack . go
  where
    go BSNil = []
    go (BSCons b bs) = byteToWord8 b : go bs

fromHS :: BS.ByteString -> ByteString
fromHS = BS.foldr (BSCons . word8ToByte) BSNil
