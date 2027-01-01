{-# LANGUAGE DerivingStrategies #-}
{-# LANGUAGE GeneralizedNewtypeDeriving #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeApplications #-}

{-| All of the decoders of 'Data' agree with the one in "Data.Reference".

See Note [Testing the agreement of the decoders]. -}
module Data.Agreement (ExhaustiveBytes (..), LargeInputBytes (..), tests) where

import Data.Reference qualified as Reference
import PlutusCore.Data (Data (..), decodeData, encodeData)
import PlutusCore.Data.Decode (decodeDataFull, decodeDataPrefix)
import PlutusCore.Flat (flat, unflat)
import PlutusCore.FlatInstances ()
import PlutusCore.Test (mapTestLimitAtLeast)

import Codec.CBOR.Decoding (Decoder)
import Codec.CBOR.Read (DeserialiseFailure, deserialiseFromBytes)
import Codec.Extras.FlatViaSerialise (FlatViaSerialise (..))
import Codec.Serialise (Serialise (..))
import Control.Monad (foldM, guard, unless, when, (>=>))
import Data.Bifunctor (bimap, first)
import Data.Bits (shiftL, shiftR, (.|.))
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.ByteString.Base16 qualified as Base16
import Data.ByteString.Char8 qualified as BSC
import Data.ByteString.Lazy qualified as BSL
import Data.Foldable (for_)
import Data.Maybe (isNothing)
import Data.Tagged (Tagged (..))
import Data.Word (Word64, Word8)
import Hedgehog
import Hedgehog.Gen qualified as Gen
import Hedgehog.Range qualified as Range
import Test.Tasty
import Test.Tasty.HUnit (assertFailure, testCase)
import Test.Tasty.Hedgehog (HedgehogTestLimit (..), testPropertyNamed)
import Test.Tasty.Options (IsOption (..), safeRead)

{- Note [Testing the agreement of the decoders]
Nodes that disagree about which bytes are a valid 'Data' object, or about its value, end up on
different chains. So whatever decodes 'Data' has to accept exactly what "Data.Reference" accepts,
no matter how unusual it is, and reject everything else. There are three kinds of tests for that:

- The exhaustive ones go through all short sequences of bytes and through all headers, in every kind
  of position within an object. Nothing that only depends on a few bytes can hide from them. The
  nightly tests use longer sequences, see 'ExhaustiveBytes'.

- The properties are for what takes more bytes than that. 'decodeDataFull' and 'decodeDataPrefix'
  treat items that repeat, bytestrings of the same length and objects with a single element in
  special ways, which begin and end at certain numbers of items and bytes. The generators are made
  to get to both sides of each of those. The nightly tests run them many more times.

- The large inputs are for what depends on the size, such as the stack that the decoders need for
  objects within objects. See 'LargeInputBytes'.

An input is always a part of a bigger buffer, and what comes after it there would often be a good
continuation. So a decoder that uses what is past the end of the input gives a different result. One
that reads it without using it goes unnoticed. -}

-- * What is compared

-- | The value and the number of bytes left, or the error and its position.
type Result = Either DeserialiseFailure (Data, Int)

run :: (forall s. Decoder s Data) -> BSL.ByteString -> Result
run decoder = fmap valueAndLeft . deserialiseFromBytes decoder
  where
    valueAndLeft (rest, d) = (d, fromIntegral $ BSL.length rest)

-- | The results of 'decodeData', 'decodeDataPrefix' and 'decodeDataFull'.
type Results = (Result, Maybe Data, Maybe Data)

actual :: ByteString -> Results
actual bytes =
  (run decodeData $ BSL.fromStrict bytes, decodeDataPrefix bytes, decodeDataFull bytes)

expected :: ByteString -> Results
expected bytes = (result, fst <$> accepted, accepted >>= \(d, left) -> d <$ guard (left == 0))
  where
    result = run Reference.decodeData $ BSL.fromStrict bytes
    accepted = either (const Nothing) Just result

-- | Some bytes to decode, and what comes after them in the same buffer.
data Input = Input ByteString ByteString

instance Show Input where
  show (Input bytes following) = showHex bytes <> " followed by " <> showHex following

-- | The bytes of the input, where they are in the buffer.
placed :: Input -> ByteString
placed (Input bytes following) = BS.take (BS.length bytes) $ bytes <> following

-- | The input ends at the given place, but the rest of the bytes are still in the buffer.
cutAt :: ByteString -> Int -> Input
cutAt bytes n = uncurry Input $ BS.splitAt n bytes

hex :: ByteString -> ByteString
hex = either error id . Base16.decode . BSC.filter (/= ' ')

showHex :: ByteString -> String
showHex = BSC.unpack . Base16.encode

-- | The start of what 'show' gives, as some of the inputs have megabytes.
abbreviated :: Show a => a -> String
abbreviated a = case splitAt 2000 $ show a of
  (start, "") -> start
  (start, _) -> start <> "..."

-- * Headers

-- | The kinds of data items, which are the upper three bits of the initial byte.
data Major = Unsigned | Negative | Bytes | Text | Array | Pairs | Tag | Simple
  deriving stock (Enum)

initialByte :: Major -> Word8 -> Word8
initialByte major low = fromIntegral (fromEnum major) `shiftL` 5 .|. low

-- | How many bytes the argument of a header takes, where none means that it's in the initial byte.
newtype Width = Width Int
  deriving stock (Eq, Ord)

-- | All widths that are enough for the given argument.
widthsFor :: Word64 -> [Width]
widthsFor n =
  [Width 0 | n < 24] <> [Width w | w <- [1, 2, 4], n `shiftR` (8 * w) == 0] <> [Width 8]

header :: Major -> Width -> Word64 -> ByteString
header major (Width width) n = BS.cons (initialByte major low) $ bigEndian width n
  where
    low = case width of
      0 -> fromIntegral n
      1 -> 24
      2 -> 25
      4 -> 26
      _ -> 27

-- | The header of an item of unknown length, which goes on until 'end'.
indefinite :: Major -> ByteString
indefinite major = BS.singleton $ initialByte major 31

-- | The end marker of an item of unknown length.
end :: ByteString
end = BS.singleton 0xFF

-- | The lowest bytes of a number.
bigEndian :: Int -> Word64 -> ByteString
bigEndian width n = BS.pack [fromIntegral $ n `shiftR` (8 * i) | i <- [width - 1, width - 2 .. 0]]

-- | Arguments next to those at which something changes.
boundaries :: [Word64]
boundaries =
  [0 .. 3]
    <> concatMap
      (\n -> [n - 1, n, n + 1])
      [ 24 -- needs a byte of its own
      , 64 -- the longest bytestring
      , 102 -- the tag of any constructor
      , 121 -- the tags of the constructors 0 to 6
      , 127
      , 1280 -- the tags of the constructors 7 to 127
      , 1400
      , 2 ^ (8 :: Int)
      , 2 ^ (16 :: Int)
      , 2 ^ (32 :: Int)
      , 2 ^ (63 :: Int) -- negative as an 'Int'
      ]
    <> [maxBound - 1, maxBound]

{-| Every initial byte, with every argument of a single byte and with the 'boundaries' for the wider
ones. That includes the initial bytes that aren't the start of anything. -}
headers :: [ByteString]
headers =
  [BS.pack [byte, n] | byte <- withLow 24, n <- [minBound ..]]
    <> [ BS.cons byte $ bigEndian width n
       | (low, width) <- [(25, 2), (26, 4), (27, 8)]
       , byte <- withLow low
       , n <- boundaries
       , width == 8 || n `shiftR` (8 * width) == 0
       ]
    <> [BS.singleton $ initialByte major low | major <- majors, low <- [0 .. 23] <> [28 .. 31]]
  where
    majors = [Unsigned, Negative, Bytes, Text, Array, Pairs, Tag, Simple]
    withLow low = [initialByte major low | major <- majors]

-- * Exhaustive tests

{-| The exhaustive test goes through all sequences of up to this number of bytes. Each further byte
takes 256 times as long. -}
newtype ExhaustiveBytes = ExhaustiveBytes Int
  deriving newtype (Read)

instance IsOption ExhaustiveBytes where
  defaultValue = ExhaustiveBytes 2
  parseValue = safeRead
  optionName = Tagged "data-exhaustive-bytes"
  optionHelp = Tagged "Length of the byte sequences that the decoders of Data are tested with"

-- | The start of an object, up to each kind of position that something can be in.
positions :: [(TestName, ByteString)]
positions =
  [ ("at the start", "")
  , ("the only element of a list", hex "81")
  , ("the last element of a list", hex "82 00")
  , ("an element of a list of unknown length", hex "9f 00")
  , ("the length of a list", hex "98")
  , ("a key", hex "a1")
  , ("a value", hex "a1 00")
  , ("a key in a map of unknown length", hex "bf 00 00")
  , ("a value in a map of unknown length", hex "bf 00")
  , ("a tag", hex "d8")
  , ("a tag of two bytes", hex "d9 05")
  , ("the arguments of a constructor", hex "d8 79")
  , ("the only argument of a constructor", hex "d8 79 81")
  , ("the pair after tag 102", hex "d8 66")
  , ("the index after tag 102", hex "d8 66 82")
  , ("the arguments after tag 102", hex "d8 66 82 00")
  , ("the end of the pair after tag 102", hex "d8 66 9f 00 80")
  , ("the bytes of a big integer", hex "c2")
  , ("the bytes of a big negative integer", hex "c3")
  , ("a chunk of a bytestring", hex "5f 41 00")
  ]

-- | Positions after which 'decodeDataFull' and 'decodeDataPrefix' are in the middle of something.
positionsInRepetitions :: [(TestName, ByteString)]
positionsInRepetitions =
  [ ("after equal elements", hex "98 20" <> times 25 "82 01 02")
  , ("after equal elements in a list of unknown length", hex "9f" <> times 30 "82 01 02")
  , ("after equal entries", hex "b8 20" <> times 30 "41 01 02")
  , ("after equal entries in a map of unknown length", hex "bf" <> times 30 "41 01 02")
  , ("after equal entries and a key", hex "bf" <> times 30 "41 01 02" <> hex "41 01")
  , ("after bytestrings of the same length", hex "98 20" <> times 12 "42 01 02")
  , ("after nested lists", times 9 "81")
  , ("after nested constructors", times 9 "d8 79 81")
  ]
  where
    times n = BS.concat . replicate n . hex

{-| Fails if the results aren't the expected ones. The exhaustive tests call this for one input at a
time, as there can be far too many for a list of them that is kept in memory. -}
checkAgreement :: Input -> IO ()
checkAgreement input =
  unless (actual bytes == expected bytes) . assertFailure $
    unlines
      [ abbreviated input
      , "expected: " <> abbreviated (expected bytes)
      , " but got: " <> abbreviated (actual bytes)
      ]
  where
    bytes = placed input

test_allSequences :: TestTree
test_allSequences =
  askOption $ \(ExhaustiveBytes longest) ->
    testGroup
      ("all sequences of up to " <> show longest <> " bytes")
      [ testCase name . for_ [0 .. longest] $ \width ->
          let go n = unless (n == 256 ^ width) $ do
                let bytes = start <> bigEndian width n
                checkAgreement $ Input bytes "\NUL\NUL"
                checkAgreement $ Input (bytes <> end) end
                go (n + 1)
           in go (0 :: Word64)
      | (name, start) <- positions
      ]

test_allHeaders :: TestTree
test_allHeaders =
  testGroup
    "all headers"
    [ testCase name . for_ headers $ \item ->
        for_ endings $ \(Input ending following) ->
          checkAgreement $ Input (start <> item <> ending) following
    | (name, start) <- positions <> positionsInRepetitions
    ]
  where
    -- Enough for any header of a length of up to 66, with and without an end marker.
    endings =
      [ Input (BS.replicate n byte <> marker) $ BS.replicate 9 byte
      | byte <- [0x00, 0x41, 0x80]
      , n <- [0, 1, 2, 23, 24, 63, 64, 65, 66, 130]
      , marker <- ["", end, end <> end]
      ]
        <> [Input (hex "81 00") end]

{-| Bytestrings of all lengths up to one more than allowed, as the key and value of a map and as the
elements of a list, whole and cut off at every place, with another one after the list, and as the
chunks of a longer one. How much is left of the input decides how the direct decoders read an
entry. -}
test_allLengths :: TestTree
test_allLengths =
  testGroup
    "bytestrings of all lengths"
    [ testCase "in a map" . for_ lengths $ \k ->
        for_ lengths $ \v -> checkAllCuts $ hex "a1" <> string k <> string v
    , testCase "in a list" . for_ lengths $ \len ->
        for_ (listsOf $ string len) checkAllCuts
    , testCase "in a list that another one follows" . for_ lengths $ \len ->
        for_ (listsOf $ string len) $ \list -> do
          checkAgreement $ Input (list <> string len) ""
          checkAgreement $ Input (hex "82" <> list <> string len) ""
    , testCase "as chunks, with headers of all sizes" . for_ lengths $ \len ->
        for_ (widthsFor len) $ \width -> do
          let chunk = stringOf width len
          for_ [[chunk], [chunk, string 1, string 2], [string 1, string 2, chunk]] $ \chunks ->
            checkAllCuts $ indefinite Bytes <> BS.concat chunks <> end
    ]
  where
    lengths = [0 .. 65]
    -- The direct decoders have another way of reading the items if the length has its own byte.
    listsOf item =
      [ header Array width n <> BS.concat (replicate (fromIntegral n) item)
      | width <- [Width 0, Width 1]
      , n <- [1 .. 4]
      ]
    string len = stringOf (minimum $ widthsFor len) len
    stringOf width len = header Bytes width len <> BS.replicate (fromIntegral len) 0x41
    checkAllCuts bytes = for_ [0 .. BS.length bytes] $ checkAgreement . cutAt bytes

-- * Large inputs

{-| How big the large inputs are. By default that's more than fits into a transaction. The nightly
tests use the size of the largest message that a node accepts from others. -}
newtype LargeInputBytes = LargeInputBytes Int
  deriving newtype (Read)

instance IsOption LargeInputBytes where
  defaultValue = LargeInputBytes 200_000
  parseValue = safeRead
  optionName = Tagged "data-large-bytes"
  optionHelp = Tagged "Size of the large inputs that the decoders of Data are tested with"

-- | What comes before and after the object inside.
data Layer = Layer ByteString ByteString

instance Show Layer where
  show (Layer start rest) = showHex start <> " .. " <> showHex rest

-- | Put the object into the layers, over and over, until it has about the given size.
nestedTo :: Int -> [Layer] -> ByteString -> ByteString
nestedTo size layers inner = BS.concat $ replicate n opening <> [inner] <> replicate n closing
  where
    opening = BS.concat [b | Layer b _ <- layers]
    closing = BS.concat [a | Layer _ a <- reverse layers]
    n = size `div` (BS.length opening + BS.length closing)

{-| The object at the given size, cut off in several places, and with something after it. All
decoders have to agree on those, and accept the whole object. -}
checkLarge :: ByteString -> IO ()
checkLarge bytes = do
  for_ [len, len - 1, len - 2, len - 100, len `div` 2] $ checkAgreement . cutAt bytes
  checkAgreement $ Input (bytes <> end) ""
  when (isNothing $ decodeDataFull bytes) . assertFailure $
    "Rejected: " <> abbreviated (Input bytes "")
  where
    len = BS.length bytes

test_deepInputs :: TestTree
test_deepInputs =
  askOption $ \(LargeInputBytes size) ->
    testGroup
      "extremely deep objects"
      [ testCase name . checkLarge $ nestedTo size [Layer (hex b) (hex a) | (b, a) <- layers] "\NUL"
      | (name, layers) <-
          [ ("lists", [("81", "")])
          , ("lists of unknown length", [("9f", "ff")])
          , ("first elements", [("82", "00")])
          , ("last elements", [("82 00", "")])
          , ("keys", [("a1", "00")])
          , ("keys in maps of unknown length", [("bf", "00 ff")])
          , ("values", [("a1 00", "")])
          , ("values in maps of unknown length", [("bf 00", "ff")])
          , ("constructors", [("d8 79 81", "")])
          , ("constructors with lists of unknown length", [("d8 79 9f", "ff")])
          , ("constructors with a tag of two bytes", [("d9 05 00 81", "")])
          , ("constructors with tag 102", [("d8 66 82 00 81", "")])
          , ("constructors with tag 102 and a pair of unknown length", [("d8 66 9f 00 81", "ff")])
          , ("different constructors", [("d8 79 81", ""), ("d8 7a 81", "")])
          ,
            ( "everything"
            , [("81", ""), ("9f 00", "ff"), ("a1 41 00", ""), ("d8 7a 82", "20"), ("bf", "80 ff")]
            )
          ]
      ]

test_longInputs :: TestTree
test_longInputs =
  askOption $ \(LargeInputBytes size) ->
    let
      -- As many of the items as there is space for, which get their number.
      fill width item = (n, BS.concat $ map item [0 .. n - 1])
        where
          n = fromIntegral size `div` width :: Word64
      known major (n, items) = header major (minimum $ widthsFor n) n <> items
      unknown major (_, items) = indefinite major <> items <> end
      hash n = hex "58 20" <> BS.replicate 24 0x61 <> bigEndian 8 n
     in
      testGroup
        "extremely long objects"
        [ testCase name $ checkLarge bytes
        | (name, bytes) <-
            [ ("equal integers", known Array . fill 1 $ const "\NUL")
            , ("equal integers, unknown length", unknown Array . fill 1 $ const "\NUL")
            , ("different integers", known Array . fill 5 $ header Unsigned (Width 4))
            , ("different hashes", known Array $ fill 34 hash)
            , ("different hashes, unknown length", unknown Array $ fill 34 hash)
            , ("short bytestrings", known Array . fill 5 $ \n -> hex "44" <> bigEndian 4 n)
            , ("different entries", known Pairs . fill 35 $ \n -> hash n <> "\NUL")
            , ("equal entries", known Pairs . fill 4 $ const (hex "81 00 81 00"))
            , ("equal entries, unknown length", unknown Pairs . fill 4 $ const (hex "81 00 81 00"))
            ,
              ( "one entry differs"
              , unknown Pairs . fill 4 $ \n ->
                  hex $ if n == 9999 then "81 00 81 01" else "81 00 81 00"
              )
            ,
              ( "constructors"
              , known Array . fill 6 $ \n ->
                  hex "d8 79 82" <> bigEndian 1 (n `mod` 24) <> hex "41 07"
              )
            , ("a bytestring in chunks", unknown Bytes $ fill 34 hash)
            , ("a bytestring in tiny chunks", unknown Bytes . fill 2 $ (hex "41" <>) . bigEndian 1)
            , ("a bytestring in empty chunks", unknown Bytes . fill 1 $ const (hex "40"))
            , -- A tenth of the size, since converting it takes quadratic time in the reference.
              ("a big integer", hex "c2" <> unknown Bytes (fill 340 hash))
            ]
        ]

-- | Random layers around a random object, over and over, whole and cut off in a random place.
prop_deepInputs :: Property
prop_deepInputs = property $ do
  layers <- forAll $ Gen.list (Range.linear 1 6) genLayer
  Encoded inner _ <- forAll genEncoded
  depth <- forAll $ Gen.int (Range.linear 1_000 50_000)
  place <- forAll $ Gen.double (Range.constant 0 1)
  let bytes = nestedTo depth layers inner
      cut = cutAt bytes . floor $ place * fromIntegral (BS.length bytes)
  for_ [Input bytes end, cut] $ \input ->
    unless (actual (placed input) == expected (placed input)) $ do
      footnote $ "expected: " <> abbreviated (expected $ placed input)
      footnote $ " but got: " <> abbreviated (actual $ placed input)
      failure

-- * Generators

-- | An object in one of its encodings.
data Encoded a = Encoded {encodedBytes :: ByteString, encodedValue :: a}
  deriving stock (Functor)

instance Show a => Show (Encoded a) where
  show (Encoded bytes d) = showHex bytes <> ", which is " <> show d

genHeader :: Major -> Word64 -> Gen ByteString
genHeader major n = do
  width <- Gen.frequency [(3, pure $ minimum widths), (1, Gen.element widths)]
  pure $ header major width n
  where
    widths = widthsFor n

-- | Something that consists of the given number of items, in both of the ways to write that.
genItemsOf :: Major -> Int -> ByteString -> Gen ByteString
genItemsOf major n items =
  Gen.choice
    [ (<> items) <$> genHeader major (fromIntegral n)
    , pure $ indefinite major <> items <> end
    ]

genWord64 :: Gen Word64
genWord64 =
  Gen.choice
    [ Gen.word64 $ Range.linear 0 30
    , Gen.element boundaries
    , Gen.word64 Range.linearBounded
    ]

-- | Lengths of up to 64 bytes, often those at which something changes.
genLength :: Gen Int
genLength =
  Gen.choice
    [ Gen.element $ [0, 1] <> [22 .. 25] <> [62 .. 64]
    , Gen.int $ Range.linear 0 9
    , Gen.int $ Range.linear 0 64
    ]

-- | A bytestring that isn't in chunks.
genChunk :: Int -> Gen (Encoded ByteString)
genChunk len = do
  value <- Gen.choice [Gen.bytes $ Range.singleton len, BS.replicate len <$> Gen.enumBounded]
  (\start -> Encoded (start <> value) value) <$> genHeader Bytes (fromIntegral len)

genBytes :: Gen (Encoded ByteString)
genBytes = Gen.frequency [(3, genLength >>= genChunk), (1, chunked)]
  where
    chunked = do
      chunks <- Gen.list (Range.linear 0 5) $ genLength >>= genChunk
      pure
        Encoded
          { encodedBytes = indefinite Bytes <> foldMap encodedBytes chunks <> end
          , encodedValue = foldMap encodedValue chunks
          }

genInteger :: Gen (Encoded Data)
genInteger = Gen.choice [small Unsigned id, small Negative complement, big 2 id, big 3 complement]
  where
    complement n = -1 - n
    small major f = do
      n <- genWord64
      (\bytes -> Encoded bytes . I . f $ toInteger n) <$> genHeader major n
    -- Unlike those of constructors, these tags aren't accepted in a longer form than needed.
    big tag f = do
      Encoded bytes digits <- genBytes
      pure . Encoded (BS.cons (initialByte Tag tag) bytes) . I . f $
        BS.foldl' (\n b -> 256 * n + toInteger b) 0 digits

genListOf :: [Encoded Data] -> Gen (Encoded [Data])
genListOf items =
  (`Encoded` map encodedValue items)
    <$> genItemsOf Array (length items) (foldMap encodedBytes items)

genConstr :: Encoded [Data] -> Gen (Encoded Data)
genConstr (Encoded args ds) = Gen.choice [compact 0 6 121, compact 7 127 1280, general]
  where
    compact lowest highest firstTag = do
      i <- Gen.word64 $ Range.constant lowest highest
      (\tag -> Encoded (tag <> args) $ Constr (toInteger i) ds)
        <$> genHeader Tag (firstTag + i - lowest)
    general = do
      i <- genWord64
      tag <- genHeader Tag 102
      index <- genHeader Unsigned i
      (\pair -> Encoded (tag <> pair) $ Constr (toInteger i) ds)
        <$> genItemsOf Array 2 (index <> args)

{-| A few items in a row, of which some repeat. From 24 items and 128 bytes on, the direct decoders
look for repetitions, see Note [Parsing repeated items] in "PlutusCore.Data.Decode". -}
genRow :: Gen a -> Gen [a]
genRow genItem =
  fmap concat . Gen.list (Range.linear 0 5) $
    Gen.frequency
      [ (3, pure <$> genItem)
      , (1, replicate <$> Gen.int (Range.linear 2 10) <*> genItem)
      , (1, replicate <$> Gen.int (Range.linear 20 140) <*> genItem)
      ]

-- | Bytestrings that mostly have the same length, as hashes do, and perhaps something else.
genSimilarBytes :: Gen [Encoded Data]
genSimilarBytes = do
  len <- genLength
  strings <- Gen.list (Range.linear 0 40) $ genChunk len
  others <- Gen.list (Range.linear 0 2) genLeaf
  pure $ map (fmap B) strings <> others <> map (fmap B) (take 3 strings)

-- | One thing in another many times, which the direct decoders handle without recursion.
genNested :: Gen (Encoded Data)
genNested = do
  layers <- genRow $ Gen.element [fmap (fmap List) . genListOf, genListOf >=> genConstr]
  inner <- genLeaf
  foldM (\d layer -> layer [d]) inner layers

genLeaf :: Gen (Encoded Data)
genLeaf = Gen.choice [genInteger, fmap B <$> genBytes]

-- | Any object, in any encoding that's valid.
genEncoded :: Gen (Encoded Data)
genEncoded = Gen.recursive Gen.choice [genLeaf] [list, constr, entries, genNested]
  where
    items = Gen.choice [genRow $ Gen.scale (`div` 2) genEncoded, genSimilarBytes]
    list = fmap List <$> (items >>= genListOf)
    constr = items >>= genListOf >>= genConstr
    entries = do
      pairs <- Gen.choice [genRow $ (,) <$> genSmaller <*> genSmaller, zip <$> items <*> items]
      let pairBytes (k, v) = encodedBytes k <> encodedBytes v
      (`Encoded` Map (map (bimap encodedValue encodedValue) pairs))
        <$> genItemsOf Pairs (length pairs) (foldMap pairBytes pairs)
    genSmaller = Gen.scale (`div` 3) genEncoded

-- | A list, constructor or map, with a few other things before and after the object inside.
genLayer :: Gen Layer
genLayer = do
  preceding <- siblings
  following <- siblings
  let bytesOf = foldMap encodedBytes
      count = length preceding + length following + 1
  start <- Gen.element ["", hex "d8 79", hex "d8 7f", hex "d9 05 00", hex "d8 66 82 18 80"]
  Gen.choice
    [ do
        known <- genHeader Array $ fromIntegral count
        pure $ Layer (start <> known <> bytesOf preceding) (bytesOf following)
    , pure $ Layer (start <> indefinite Array <> bytesOf preceding) (bytesOf following <> end)
    , do
        key <- genLeaf
        pure $ Layer (indefinite Pairs <> encodedBytes key) end
    , do
        value <- genLeaf
        known <- genHeader Pairs 1
        pure $ Layer known (encodedBytes value)
    ]
  where
    siblings = Gen.list (Range.linear 0 2) genLeaf

-- | A place in some bytes, often close to one of the ends.
genPlace :: ByteString -> Gen Int
genPlace bytes =
  Gen.choice $ Gen.int <$> [Range.linear 0 len, Range.linear len 0, Range.constant 0 len]
  where
    len = BS.length bytes

-- | Changes some bytes at one place.
genDamage :: ByteString -> Gen ByteString
genDamage bytes = do
  (front, back) <- (`BS.splitAt` bytes) <$> genPlace bytes
  new <- Gen.choice [BS.singleton <$> Gen.enumBounded, Gen.element headers]
  len <- Gen.int $ Range.linear 1 70
  let (next, others) = BS.splitAt 1 back
  Gen.element
    [ front <> new <> back
    , front <> new <> BS.drop (BS.length new) back
    , front <> BS.drop len back
    , front <> BS.take len back <> back
    , -- Mostly for lengths, numbers of items and tags that are off by one.
      front <> BS.map (+ 1) next <> others
    , front <> BS.map (subtract 1) next <> others
    ]

-- | Objects that may be damaged, cut off, or have something after them.
genInput :: Gen Input
genInput = do
  Encoded bytes _ <- genEncoded
  damages <- Gen.int $ Range.linear 0 3
  damaged <- foldM (\b _ -> genDamage b) bytes [1 .. damages]
  extra <- Gen.choice [pure "", pure end, Gen.element headers]
  Gen.choice
    [ cutAt damaged <$> genPlace damaged
    , pure $ Input damaged extra
    , pure $ Input (damaged <> extra) extra
    ]

-- * Properties

{-| Every way to write an object is accepted and gives the same value. The bytes of the next object
aren't touched. -}
prop_validEncodings :: Property
prop_validEncodings = property $ do
  Encoded bytes d <- forAll genEncoded
  following <- forAll $ Gen.element ["", end, "\NUL"]
  let whole = Input bytes following
  actual (placed whole) === (Right (d, 0), Just d, Just d)
  expected (placed whole) === (Right (d, 0), Just d, Just d)
  actual (bytes <> following) === expected (bytes <> following)

{-| An object that is cut off is rejected, wherever that is. The missing bytes come after the input,
so this also finds a decoder that reads too far. -}
prop_cutOff :: Property
prop_cutOff = property $ do
  Encoded bytes _ <- forAll genEncoded
  let len = BS.length bytes
  -- The special cases for the end of the input concern at most its last 128 bytes.
  for_ [max 0 (len - 150) .. len - 1] $ \n -> do
    let input = cutAt bytes n
        results@(_, prefix, full) = actual $ placed input
    unless (results == expected (placed input) && (prefix, full) == (Nothing, Nothing)) $ do
      annotateShow input
      results === expected (placed input)
      (prefix, full) === (Nothing, Nothing)

-- | No matter what the input is, all decoders give the results of the reference implementation.
prop_decodersAgree :: Property
prop_decodersAgree = property $ do
  input <- forAll genInput
  let bytes = placed input
      results@(result, _, _) = expected bytes
  cover 10 "accepted" $ either (const False) ((== 0) . snd) result
  cover 1 "accepted with bytes left" $ either (const False) ((> 0) . snd) result
  cover 20 "rejected" $ either (const True) (const False) result
  actual bytes === results

-- | The input of 'decodeData' can come in chunks, which may end within anything.
prop_decodersAgreeOnChunks :: Property
prop_decodersAgreeOnChunks = property $ do
  input <- forAll genInput
  sizes <- forAll . Gen.list (Range.linear 1 20) $ Gen.int (Range.linear 1 100)
  let chunks [] bytes = [bytes]
      chunks (size : more) bytes = BS.take size bytes : chunks more (BS.drop size bytes)
      bytesInChunks = BSL.fromChunks . chunks sizes $ placed input
  run decodeData bytesInChunks === run Reference.decodeData bytesInChunks

-- | 'Data' that is decoded with the reference implementation.
newtype ReferenceData = ReferenceData {unReferenceData :: Data}

instance Serialise ReferenceData where
  encode = encodeData . unReferenceData
  decode = ReferenceData <$> Reference.decodeData

-- | 'Data' in a script is decoded in the same way, with the same errors.
prop_scriptsAgree :: Property
prop_scriptsAgree = property $ do
  script <- flat . placed <$> forAll genInput
  first show (unflat @Data script)
    === bimap show (unReferenceData . unFlatViaSerialise) (unflat script)

tests :: TestTree
tests =
  testGroup
    "agreement with the reference implementation"
    [ test_allSequences
    , test_allHeaders
    , test_allLengths
    , test_deepInputs
    , test_longInputs
    , adjustOption fewer $
        testPropertyNamed "random objects, extremely deep" "prop_deepInputs" prop_deepInputs
    , testAtLeast 5000 "valid encodings" "prop_validEncodings" prop_validEncodings
    , testAtLeast 1000 "objects that are cut off" "prop_cutOff" prop_cutOff
    , testAtLeast 20000 "any input" "prop_decodersAgree" prop_decodersAgree
    , testAtLeast 1000 "input in chunks" "prop_decodersAgreeOnChunks" prop_decodersAgreeOnChunks
    , testAtLeast 1000 "Data in scripts" "prop_scriptsAgree" prop_scriptsAgree
    ]
  where
    -- These take a thousand times as long as others.
    fewer (HedgehogTestLimit n) = HedgehogTestLimit . Just $ maybe 50 (max 1 . (`div` 100)) n
    -- The nightly tests set the number of tests themselves.
    testAtLeast n name ident = testPropertyNamed name ident . mapTestLimitAtLeast n id
