{-| Compares the operations of "PlutusCore.Bitwise" with simple models of them.

The operations work on whole words where they can, and some read their input without copying it
first. So the inputs here have lengths on both sides of a multiple of eight, and start at any
offset into a bigger buffer. -}
module Bitwise.Spec (tests) where

import PlutusCore.Bitwise
import PlutusCore.Builtin (BuiltinResult (..))

import Data.Bits (complement, popCount, shiftL, shiftR, testBit, xor, (.&.), (.|.))
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.List (find, foldl')
import Data.Word (Word8)
import Test.Tasty
import Test.Tasty.QuickCheck hiding ((.&.))

-- | A bytestring that is a slice of a bigger one.
newtype Slice = Slice ByteString
  deriving stock (Show)

instance Arbitrary Slice where
  arbitrary = do
    offset <- chooseInt (0, 9)
    len <- chooseInt (0, 40)
    padding <- chooseInt (0, 9)
    byte <- elements [arbitrary, elements [0x00, 0xFF], pure 0x00]
    Slice . BS.take len . BS.drop offset . BS.pack <$> vectorOf (offset + len + padding) byte
  shrink (Slice bs) = [Slice $ BS.take n bs | n <- shrink $ BS.length bs]

bitLength :: ByteString -> Int
bitLength bs = 8 * BS.length bs

-- | Read a bytestring as a big-endian number, so that the bit indices are those of CIP-122.
toNumber :: ByteString -> Integer
toNumber = BS.foldl' (\acc byte -> acc `shiftL` 8 .|. toInteger byte) 0

-- | The inverse of 'toNumber' for a given length. Any higher bits are dropped.
fromNumber :: Int -> Integer -> ByteString
fromNumber len n = BS.pack [fromInteger $ n `shiftR` (8 * i) | i <- [len - 1, len - 2 .. 0]]

-- | An amount to shift or rotate by: often within the length, sometimes far outside of it.
genMove :: ByteString -> Gen Integer
genMove bs =
  frequency
    [ (8, toInteger <$> chooseInt (-bitLength bs - 9, bitLength bs + 9))
    , (1, elements [toInteger (minBound :: Int), toInteger (maxBound :: Int)])
    , (1, elements [-(2 ^ (70 :: Int)), 2 ^ (70 :: Int)])
    ]

prop_binary
  :: (Bool -> ByteString -> ByteString -> ByteString)
  -> (Word8 -> Word8 -> Word8)
  -> Bool
  -> Slice
  -> Slice
  -> Property
prop_binary operation onBytes shouldPad (Slice bs1) (Slice bs2) =
  operation shouldPad bs1 bs2 === common <> rest
  where
    common = BS.packZipWith onBytes bs1 bs2
    longer = if BS.length bs1 < BS.length bs2 then bs2 else bs1
    rest = if shouldPad then BS.drop (BS.length common) longer else BS.empty

prop_complement :: Slice -> Property
prop_complement (Slice bs) = complementByteString bs === BS.map complement bs

prop_shift :: Slice -> Property
prop_shift (Slice bs) =
  forAll (genMove bs) $ \move ->
    shiftByteString bs move === fromNumber (BS.length bs) (shifted move)
  where
    shifted move
      | abs move >= toInteger (bitLength bs) = 0
      | move >= 0 = toNumber bs `shiftL` fromInteger move
      | otherwise = toNumber bs `shiftR` fromInteger (negate move)

prop_rotate :: Slice -> Property
prop_rotate (Slice bs) =
  forAll (genMove bs) $ \move ->
    rotateByteString bs move === if BS.null bs then bs else fromNumber (BS.length bs) (rotated move)
  where
    rotated move =
      let left = fromInteger $ move `mod` toInteger (bitLength bs)
       in toNumber bs `shiftL` left .|. toNumber bs `shiftR` (bitLength bs - left)

prop_countSetBits :: Slice -> Property
prop_countSetBits (Slice bs) = countSetBits bs === popCount (toNumber bs)

prop_findFirstSetBit :: Slice -> Property
prop_findFirstSetBit (Slice bs) =
  findFirstSetBit bs === maybe (-1) id (find (testBit $ toNumber bs) [0 .. bitLength bs - 1])

prop_writeBits :: Slice -> Bool -> Property
prop_writeBits (Slice bs) bit =
  forAll genIndices $ \indices ->
    case writeBits bs indices bit of
      BuiltinSuccess result
        | all inBounds indices ->
            result === fromNumber (BS.length bs) (foldl' write (toNumber bs) indices)
      BuiltinFailure {} | not $ all inBounds indices -> property True
      _ -> counterexample "wrong about which indices are in bounds" False
  where
    inBounds index = 0 <= index && index < toInteger (bitLength bs)
    write number index
      | testBit number (fromInteger index) == bit = number
      | otherwise = number `xor` (1 `shiftL` fromInteger index)
    genInBounds = if BS.null bs then [] else [toInteger <$> chooseInt (0, bitLength bs - 1)]
    genAnywhere =
      elements $
        [-1, toInteger $ bitLength bs]
          <> [ sign * 2 ^ power + offset
             | sign <- [-1, 1]
             , power <- [63, 64 :: Int]
             , offset <- [-1, 0, 1]
             ]
    genIndices = do
      valid <- if null genInBounds then pure [] else listOf $ oneof genInBounds
      invalid <- frequency [(3, pure []), (1, pure <$> genAnywhere)]
      shuffle $ valid <> invalid

-- | None of the operations may write to its input, even though some do not copy it.
prop_inputUnchanged :: Slice -> Slice -> Property
prop_inputUnchanged (Slice bs1) (Slice bs2) =
  forAll (genMove bs1) $ \move ->
    let copies = (BS.copy bs1, BS.copy bs2)
        sizes =
          BS.length
            <$> [ andByteString True bs1 bs2
                , orByteString True bs1 bs2
                , xorByteString True bs1 bs2
                , complementByteString bs1
                , shiftByteString bs1 move
                , rotateByteString bs1 move
                , foldr const BS.empty $ writeBits bs1 [0 .. toInteger (bitLength bs1) - 1] True
                ]
     in fst copies `seq` snd copies `seq` sum sizes `seq` (bs1, bs2) === copies

tests :: TestTree
tests =
  testGroup
    "Bitwise"
    [ testProperty "andByteString" $ prop_binary andByteString (.&.)
    , testProperty "orByteString" $ prop_binary orByteString (.|.)
    , testProperty "xorByteString" $ prop_binary xorByteString xor
    , testProperty "complementByteString" prop_complement
    , testProperty "shiftByteString" $ withNumTests 1000 prop_shift
    , testProperty "rotateByteString" $ withNumTests 1000 prop_rotate
    , testProperty "countSetBits" prop_countSetBits
    , testProperty "findFirstSetBit" prop_findFirstSetBit
    , testProperty "writeBits" $ withNumTests 1000 prop_writeBits
    , testProperty "the input is left unchanged" prop_inputUnchanged
    ]
