{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE TypeApplications #-}

-- | Tests of the CBOR decoder, the equality and the memory usage of 'Data'.
module Data.Spec (tests) where

import PlutusCore.Data (Data (..))
import PlutusCore.Data.Decode (decodeDataFull, decodeDataPrefix)
import PlutusCore.Evaluation.Machine.CostStream (sumCostStream)
import PlutusCore.Evaluation.Machine.ExMemoryUsage
  ( CostRose
  , DataNodeCount (..)
  , ExMemoryUsage (..)
  , flattenCostRose
  )
import PlutusCore.Flat (flat, unflat)
import PlutusCore.FlatInstances ()
import PlutusCore.Generators.QuickCheck.Builtin ()

import Codec.CBOR.Read (deserialiseFromBytes)
import Codec.Extras.FlatViaSerialise (FlatViaSerialise (..))
import Codec.Serialise (DeserialiseFailure (..), decode, deserialiseOrFail, serialise)
import Control.Monad (guard)
import Data.Bifunctor (bimap, first)
import Data.Bits (shiftR)
import Data.ByteString qualified as BS
import Data.ByteString.Lazy qualified as BSL
import Data.List (isPrefixOf, unfoldr)
import Data.SatInt (fromSatInt)
import Data.Word (Word8)
import Test.Tasty
import Test.Tasty.HUnit
import Test.Tasty.QuickCheck

{- Note [Encodings of Data]
There are many ways to write the same 'Data' in CBOR, and the encoder only uses one of them. Others
are on the chain already, so the decoder has to keep accepting all of the forms below, and it has to
keep rejecting what it rejects now. A node that disagrees with the others about either forks off.
-}

decodeOrFail :: [Word8] -> Either String Data
decodeOrFail = either (\(DeserialiseFailure _ err) -> Left err) Right . deserialiseOrFail . BSL.pack

-- | The head of a bytestring of a length from 24 to 255.
longBytes :: Word8 -> [Word8]
longBytes n = [0x58, n] <> replicate (fromIntegral n) 0x61

bytesOf :: Int -> Data
bytesOf n = B $ BS.replicate n 0x61

-- See Note [Encodings of Data].
accepted :: [(String, [Word8], Data)]
accepted =
  [ ("smallest integer form", [0x17], I 23)
  , ("integer in a longer form than needed", [0x1B, 0, 0, 0, 0, 0, 0, 0, 1], I 1)
  , ("largest 64-bit integer", 0x1B : replicate 8 0xFF, I $ 2 ^ (64 :: Int) - 1)
  , ("smallest 64-bit negative integer", 0x3B : replicate 8 0xFF, I . negate $ 2 ^ (64 :: Int))
  , ("small integer as a big one", [0xC2, 0x41, 0x05], I 5)
  , ("small negative integer as a big one", [0xC3, 0x41, 0x05], I (-6))
  , ("big integer with leading zeros", [0xC2, 0x43, 0, 0, 1], I 1)
  , ("empty big integer", [0xC2, 0x40], I 0)
  , ("big integer in chunks", [0xC2, 0x5F, 0x41, 1, 0x41, 0, 0xFF], I 256)
  , ("64 bytes", longBytes 64, bytesOf 64)
  , ("two chunks of 64 bytes", [0x5F] <> longBytes 64 <> longBytes 64 <> [0xFF], bytesOf 128)
  , ("no chunks", [0x5F, 0xFF], bytesOf 0)
  , ("list of a known length", [0x82, 1, 2], List [I 1, I 2])
  , ("list of an unknown length", [0x9F, 1, 2, 0xFF], List [I 1, I 2])
  , ("map of a known length", [0xA1, 1, 2], Map [(I 1, I 2)])
  , ("map of an unknown length", [0xBF, 1, 2, 3, 4, 0xFF], Map [(I 1, I 2), (I 3, I 4)])
  , ("map with a repeated key", [0xA2, 1, 2, 1, 3], Map [(I 1, I 2), (I 1, I 3)])
  , ("tag 121", [0xD8, 121, 0x80], Constr 0 [])
  , ("tag 127", [0xD8, 127, 0x81, 1], Constr 6 [I 1])
  , ("tag 1280", [0xD9, 0x05, 0x00, 0x80], Constr 7 [])
  , ("tag 1400", [0xD9, 0x05, 0x78, 0x9F, 1, 0xFF], Constr 127 [I 1])
  , ("tag 121 in a longer form than needed", [0xD9, 0, 121, 0x80], Constr 0 [])
  , ("tag 102", [0xD8, 102, 0x82, 0, 0x81, 1], Constr 0 [I 1])
  , ("tag 102 with a list of an unknown length", [0xD8, 102, 0x9F, 9, 0x80, 0xFF], Constr 9 [])
  ,
    ( "largest constructor index"
    , [0xD8, 102, 0x82, 0x1B] <> replicate 8 0xFF <> [0x80]
    , Constr (2 ^ (64 :: Int) - 1) []
    )
  ]

-- See Note [Encodings of Data].
rejected :: [(String, [Word8], String)]
rejected =
  [ ("65 bytes", longBytes 65, "ByteString exceeds 64 bytes")
  , ("chunk of 65 bytes", [0x5F] <> longBytes 65 <> [0xFF], "ByteString exceeds 64 bytes")
  , ("big integer of 65 bytes", 0xC2 : longBytes 65, "ByteString exceeds 64 bytes")
  , ("text", [0x61, 0x61], "Unrecognized value of type TypeString")
  , ("boolean", [0xF5], "Unrecognized value of type TypeBool")
  , ("break instead of an element", [0x81, 0xFF], "Unrecognized value of type TypeBreak")
  , ("break instead of a value", [0xBF, 1, 0xFF], "Unrecognized value of type TypeBreak")
  , ("tag 120", [0xD8, 120, 0x80], "Unrecognized tag 120")
  , ("tag 128", [0xD8, 128, 0x80], "Unrecognized tag 128")
  , ("tag 1279", [0xD9, 0x04, 0xFF, 0x80], "Unrecognized tag 1279")
  , ("tag 1401", [0xD9, 0x05, 0x79, 0x80], "Unrecognized tag 1401")
  , ("tag 102 with one element too many", [0xD8, 102, 0x83, 0, 0x80, 0], twoElements)
  ,
    ( "tag 102 with three elements of an unknown length"
    , [0xD8, 102, 0x9F, 0, 0x80, 0, 0xFF]
    , twoElements
    )
  , ("arguments that are not a list", [0xD8, 121, 0xA0], "expected list len or indef")
  , ("negative constructor index", [0xD8, 102, 0x82, 0x20, 0x80], "expected word")
  , ("list that ends early", [0x82, 1], "end of input")
  , ("no input", [], "end of input")
  ]
  where
    twoElements = "Expected exactly two elements"

prop_decodeEncode :: Data -> Property
prop_decodeEncode d = decodeOrFail (BSL.unpack $ serialise d) === Right d

-- | Anything cut off is rejected rather than read past its end.
prop_decodeTruncated :: Data -> Property
prop_decodeTruncated d =
  forAll (chooseInt (0, length encoded - 1)) $ \n ->
    either (const True) (const False) . decodeOrFail $ take n encoded
  where
    encoded = BSL.unpack $ serialise d

{-| 'decodeDataPrefix' accepts the same bytes as the ordinary decoder and gives the same value.
'decodeDataFull' also does, unless something follows after the object.
See Note [Parsing Data directly]. -}
agreesWithDecoder :: [Word8] -> Property
agreesWithDecoder bytes =
  decodeDataPrefix input === fmap snd expected
    .&&. decodeDataFull input === (expected >>= \(rest, d) -> d <$ guard (BSL.null rest))
  where
    input = BS.pack bytes
    expected = either (const Nothing) Just . deserialiseFromBytes decode $ BSL.pack bytes

prop_decodePrefixAgrees :: Property
prop_decodePrefixAgrees = forAll genDamagedEncoding agreesWithDecoder

{-| 'Data' within a script is decoded in the same way as by the ordinary decoder, with the same
errors. Both ignore bytes after the end of the 'Data' object. -}
prop_flatAgreesWithDecoder :: Property
prop_flatAgreesWithDecoder =
  forAll genDamagedEncoding $ \bytes ->
    let script = flat $ BS.pack bytes
     in first show (unflat @Data script)
          === bimap show unFlatViaSerialise (unflat @(FlatViaSerialise Data) script)

-- | Valid encodings, also with a few bytes changed, removed or added.
genDamagedEncoding :: Gen [Word8]
genDamagedEncoding = genEncoding >>= genDamage
  where
    genEncoding = oneof [BSL.unpack . serialise <$> arbitrary @Data, elements examples]
    examples = [bytes | (_, bytes, _) <- accepted] <> [bytes | (_, bytes, _) <- rejected]
    -- Bytes that start something are more interesting than any others.
    genByte =
      oneof
        [ arbitrary
        , elements $ [0x5F, 0x9F, 0xBF, 0xC2, 0xC3, 0xD8, 0xD9, 0xFF] <> [0 .. 0x1F]
        ]
    genDamage bytes = do
      ix <- chooseInt (0, length bytes)
      let (front, back) = splitAt ix bytes
      oneof
        [ pure bytes
        , pure front
        , (\byte -> front <> [byte] <> back) <$> genByte
        , (\byte -> front <> [byte] <> drop 1 back) <$> genByte
        , pure $ front <> drop 1 back
        ]

{-| Lists and maps with many repeated items, and with keys and values of all sizes up to the limit,
that end at any place. See Note [Parsing repeated items]. -}
prop_decodePrefixAgreesOnRepeated :: Property
prop_decodePrefixAgreesOnRepeated = forAll gen agreesWithDecoder
  where
    gen = do
      isMap <- arbitrary
      items <- concat <$> listOf1 (replicate <$> elements [1, 2, 7, 8, 9, 40] <*> genItem isMap)
      extra <- chooseInt (-1, 1)
      let n = length items + extra
          tag = if isMap then 0xA0 else 0x80
      (header, end) <-
        elements
          [ ([tag + 0x19, fromIntegral (n `div` 256), fromIntegral (n `mod` 256)], [])
          , ([tag + 0x1F], [0xFF])
          ]
      rest <- elements [[], [0xFF], [0x00]]
      let bytes = header <> concat items <> end <> rest
      cut <- frequency [(2, pure 0), (1, chooseInt (0, min 100 (length bytes)))]
      pure $ take (length bytes - cut) bytes
    genItem isMap = if isMap then (<>) <$> genOne <*> genOne else genOne
    genOne =
      oneof
        [ do
            n <- chooseInt (0, 65)
            let size = if n < 24 then [0x40 + fromIntegral n] else [0x58, fromIntegral n]
            pure $ size <> replicate n 0x41
        , elements [[0x05], [0x18, 0xC8], [0x81, 0x05]]
        , elements [[0xD8, 0x79, 0x80], [0xD8, 0x7A, 0x9F, 0xFF]]
        ]

{-| Objects with a single element nested in each other, and lists of bytestrings that mostly have
the same length, that end at any place. Both are parsed in a special way. -}
prop_decodePrefixAgreesOnNested :: Property
prop_decodePrefixAgreesOnNested = forAll gen agreesWithDecoder
  where
    gen = do
      bytes <- oneof [nested, strings]
      cut <- frequency [(2, pure 0), (1, chooseInt (0, min 100 (length bytes)))]
      pure $ take (length bytes - cut) bytes
    nested = do
      headers <- concat <$> listOf1 (replicate <$> elements [1, 2, 3, 40] <*> genHeader)
      inner <- elements [[0x05], [0x37], [0x18, 0x18], [0x80], [0x82, 0x05, 0x41, 0x41], [0xFF]]
      pure $ concat headers <> inner
    genHeader =
      frequency
        [ (3, pure [0x81])
        , (2, constr <$> chooseInt (120, 128))
        , (1, pure [0xD8, 0x79, 0x80])
        ]
    constr tag = [0xD8, fromIntegral tag, 0x81]
    strings = do
      size <- chooseInt (0, 25)
      count <- chooseInt (0, 60)
      other <- elements [[], [0x05], [0x41, 0x41], [0x81, 0x05], [0xFF]]
      let extra = if null other then 0 else 1
          header = if size < 24 then [0x40 + fromIntegral size] else [0x58, fromIntegral size]
          string i = header <> replicate size (fromIntegral i)
      following <- chooseInt (0, 3)
      declared <- (count + extra + following +) <$> chooseInt (-1, 1)
      pure $
        [0x98, fromIntegral $ max 0 declared]
          <> concatMap string [1 .. count]
          <> other
          <> concatMap string [1 .. following]

-- | All inputs of up to two bytes.
prop_decodePrefixAgreesOnShort :: Property
prop_decodePrefixAgreesOnShort =
  once . conjoin $
    agreesWithDecoder <$> [] : [[b] | b <- bytes] <> [[b1, b2] | b1 <- bytes, b2 <- bytes]
  where
    bytes = [minBound .. maxBound]

{-| 'Ord' is derived, and knows about every constructor and field. An 'Eq' that disagrees with it
is wrong. The interesting values to compare are those that hardly differ, as shrinking gives. There
are too many of those for big values. -}
prop_eqAgreesWithOrd :: Property
prop_eqAgreesWithOrd =
  forAll (scale (`div` 5) $ arbitrary @Data) $ \d1 ->
    forAll (elements $ d1 : shrink d1) $ \d2 ->
      (d1 == d2, d2 == d1) === (compare d1 d2 == EQ, compare d2 d1 == EQ)

nodesOf :: Data -> [Data]
nodesOf d =
  d : case d of
    Constr _ ds -> concatMap nodesOf ds
    Map es -> concatMap (\(k, v) -> nodesOf k <> nodesOf v) es
    List ds -> concatMap nodesOf ds
    I _ -> []
    B _ -> []

totalUsage :: CostRose -> Integer
totalUsage = fromSatInt . sumCostStream . flattenCostRose

-- | The number of 64-bit words, which is one for zero.
integerUsage :: Integer -> Integer
integerUsage = max 1 . toInteger . length . unfoldr word . abs
  where
    word n = if n == 0 then Nothing else Just ((), n `shiftR` 64)

prop_integerMemoryUsage :: Property
prop_integerMemoryUsage =
  forAll genInteger $ \n -> totalUsage (memoryUsage n) === integerUsage n
  where
    -- Mostly next to where another word is needed.
    genInteger = do
      power <- elements [0, 1, 62, 63, 64, 65, 127, 128, 129, 191, 192, 512]
      offset <- chooseInteger (-2, 2)
      sign <- elements [-1, 1]
      pure $ sign * (2 ^ (power :: Int) + offset)

prop_dataMemoryUsage :: Data -> Property
prop_dataMemoryUsage d = totalUsage (memoryUsage d) === sum (nodeUsage <$> nodesOf d)
  where
    nodeUsage = \case
      I n -> 4 + integerUsage n
      B b -> 4 + max 1 ((toInteger (BS.length b) + 7) `div` 8)
      _ -> 4

prop_dataNodeCount :: Data -> Property
prop_dataNodeCount d =
  totalUsage (memoryUsage $ DataNodeCount d) === toInteger (length $ nodesOf d)

tests :: TestTree
tests =
  testGroup
    "Data"
    [ testGroup
        "accepted encodings"
        [ testCase name $ decodeOrFail bytes @?= Right expected
        | (name, bytes, expected) <- accepted
        ]
    , testGroup
        "rejected encodings"
        [ testCase name $ case decodeOrFail bytes of
            Left err -> assertBool err $ expected `isPrefixOf` err
            Right d -> assertFailure $ "Decoded to " <> show d
        | (name, bytes, expected) <- rejected
        ]
    , testProperty "decoding gives back what was encoded" prop_decodeEncode
    , testProperty "truncated encodings are rejected" prop_decodeTruncated
    , testProperty "decodeDataPrefix agrees with the decoder" $
        withNumTests 5000 prop_decodePrefixAgrees
    , testProperty "decodeDataPrefix agrees with the decoder on short inputs" $
        prop_decodePrefixAgreesOnShort
    , testProperty "decodeDataPrefix agrees with the decoder on repeated items" $
        withNumTests 5000 prop_decodePrefixAgreesOnRepeated
    , testProperty "decodeDataPrefix agrees with the decoder on nested items and strings" $
        withNumTests 5000 prop_decodePrefixAgreesOnNested
    , testProperty "Data within scripts is decoded like by the decoder" $
        withNumTests 5000 prop_flatAgreesWithDecoder
    , testProperty "equality agrees with the derived ordering" $
        withNumTests 1000 prop_eqAgreesWithOrd
    , testProperty "memory usage of integers" $ withNumTests 1000 prop_integerMemoryUsage
    , testProperty "memory usage" prop_dataMemoryUsage
    , testProperty "node count" prop_dataNodeCount
    ]
