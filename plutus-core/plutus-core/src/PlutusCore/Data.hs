{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE DeriveAnyClass #-}
{-# LANGUAGE DeriveDataTypeable #-}
{-# LANGUAGE DerivingStrategies #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE TypeApplications #-}
-- See Note [Decoding Data efficiently].
{-# OPTIONS_GHC -fno-cpr-anal #-}
{-# OPTIONS_GHC -fno-full-laziness #-}

module PlutusCore.Data (Data (..)) where

import Codec.CBOR.Decoding (Decoder)
import Codec.CBOR.Decoding qualified as CBOR
import Codec.CBOR.Encoding (Encoding)
import Codec.CBOR.Encoding qualified as CBOR
import Codec.CBOR.Magic qualified as CBOR
import Codec.Serialise (Serialise (decode, encode))
import Control.DeepSeq (NFData (..))
import Control.Monad (unless)
import Data.ByteString qualified as BS
import Data.ByteString.Base64 qualified as Base64
import Data.Data qualified
import Data.Hashable
import Data.Text.Encoding qualified as Text
import Data.Word (Word64)
import GHC.Exts (int2Word#, noinline, (+#))
import GHC.Generics
import GHC.Num (Integer (..), integerComplement)
import NoThunks.Class
import Prettyprinter
import Prelude

import PlutusCore.Bitwise (integerToBytesBE)

-- Attempting to make this strict made code slower by 2%,
-- see https://github.com/IntersectMBO/plutus/pull/4622
{-| A generic "data" type.

The main constructor 'Constr' represents a datatype value in sum-of-products
form: @Constr i args@ represents a use of the @i@th constructor along with its arguments.

The other constructors are various primitives. -}
data Data
  = Constr Integer [Data]
  | Map [(Data, Data)]
  | List [Data]
  | I Integer
  | B BS.ByteString
  deriving stock (Show, Read, Eq, Ord, Generic, Data.Data.Data)
  deriving anyclass (Hashable, NoThunks)

-- Written out, because the derived instance is slower with @-fno-cpr-anal@.
instance NFData Data where
  rnf = \case
    Constr i ds -> rnf i `seq` rnfList ds
    Map es -> rnfEntries es
    List ds -> rnfList ds
    I i -> rnf i
    B b -> rnf b
    where
      rnfList [] = ()
      rnfList (d : ds) = rnf d `seq` rnfList ds
      rnfEntries [] = ()
      rnfEntries ((k, v) : es) = rnf k `seq` rnf v `seq` rnfEntries es

instance Pretty Data where
  pretty = \case
    Constr _ ds -> angles (sep (punctuate comma (fmap pretty ds)))
    Map entries ->
      braces (sep (punctuate comma (fmap (\(k, v) -> pretty k <> ":" <+> pretty v) entries)))
    List ds -> brackets (sep (punctuate comma (fmap pretty ds)))
    I i -> pretty i
    B b ->
      -- Base64 encode the ByteString since it may contain arbitrary bytes
      pretty (Text.decodeLatin1 (Base64.encode b))

{- Note [Encoding via Term]
We want to write a custom encoder/decoder for Data (i.e. not use the Generic version), but actually
doing this is a pain. So instead we go via the CBOR 'Term' representation, which lets us process a
more structured representation, which is a lot easier.
-}

instance Serialise Data where
  -- See Note [Encoding via Term]
  encode = encodeData
  decode = decodeData

{- Note [CBOR alternative tags]
We've proposed to add additional tags to the CBOR standard to cover (essentially) sum types.
This is exactly what we need to encode the 'Constr' constructor of 'Data' in an unambiguous way.

The tags aren't *quite* accepted yet, but they're clearly going to accept so we might as well
start using them.

The scheme is:
- Alternatives 0-6 -> tags 121-127, followed by the arguments in a list
- Alternatives 7-127 -> tags 1280-1400, followed by the arguments in a list
- Any alternatives, including those that don't fit in the above -> tag 102 followed by a list
containing an unsigned integer for the actual alternative, and then the arguments in a (nested!)
list.
-}

{- Note [The 64-byte limit]
We impose a 64-byte *on-the-wire* limit on the leaves of a serialized 'Data'. This prevents people
from inserting Mickey Mouse entire.

The simplest way of doing this is to check during deserialization that we never deserialize
something that uses more than 64-bytes, and this is largely what we do. Then it's the user's problem
to not produce something too big.

But this is quite inconvenient, so see Note [Evading the 64-byte limit] for how we get around this.
-}

{- Note [Evading the 64-byte limit]
Implementing Note [The 64-byte limit] naively would be quite annoying:
- Users would be responsible for not creating Data values with leaves that were too big.
- If a script *required* such a thing (e.g. a counter that somehow got above 64 bytes), then the
user is totally stuck: the script demands something they cannot represent.

This is unpleasant and introduces limits. Probably limits that nobody will hit, but it's nicer to
just not have them.
And it turns out that we can evade the problem with some clever encoding.

The fundamental trick is that an *indefinite-length* CBOR bytestring is just as obfuscated as a list
of bytestrings, since it consists of a list of definite-length chunks, and each definite-length
chunk must be *tagged* (at least with the size).
So we get a sequence like:

   <list start>
   <chunk length metadata>
   <chunk>
   <chunk length metadata>
   ...
   <list end>

The chunk length metadata has a prescribed format, such that it's difficult to manipulate it so that
it matches your "desired" data.
So this effectively breaks up the bytestring in much the same way as a list of <64 byte bytestrings.

So that solves the problem for bytestrings on the encoding side:
- if they are <=64 bytes, we can just encode them as a normal bytestring
- if they are >64 bytes, we encode them as indefinite-length bytestrings with 64-byte chunks

On the decoding side, we need to check when we decode that we never decode a definite-length
bytestring of >64 bytes. That covers our two cases:
- Short definite-length bytestrings are fine
- Long indefinite-length bytestrings are just made of short definite-length bytestings.

Unfortunately this all means that we have to write our own encoders/decoders so we can produce
chunks of the right size and check the sizes when we decode, but that's okay. Users need to do the
same thing: anyone encoding `Data` with their own encoders who doesn't split up big bytestrings in
this way will get failures when we decode them.

For integers, we have two cases. Small integers (<=64bits) can be encoded normally. Big integers are
already encoded *with a byte string*. The spec allows this to be an indefinite-length bytestring
(although cborg doesn't like it), so we can reuse our trick.
Again, we need to write some manual encoders/decoders.
-}

-- | Turn Data into a CBOR Term.
encodeData :: Data -> Encoding
encodeData = \case
  -- See Note [CBOR alternative tags]
  Constr i ds | 0 <= i && i < 7 -> CBOR.encodeTag (121 + fromIntegral i) <> encodeList ds
  Constr i ds | 7 <= i && i < 128 -> CBOR.encodeTag (1280 + (fromIntegral i - 7)) <> encodeList ds
  Constr i ds
    | otherwise ->
        let tagEncoding =
              if fromIntegral (minBound @Word64) <= i && i <= fromIntegral (maxBound @Word64)
                then CBOR.encodeWord64 (fromIntegral i)
                -- This is a "correct"-ish encoding of the tag, but it will *not* deserialise, since
                -- we insist on a 'Word64' when we deserialise.
                -- So this is really a "soft" failure, without using 'error' or something.
                else CBOR.encodeInteger i
         in CBOR.encodeTag 102 <> CBOR.encodeListLen 2 <> tagEncoding <> encodeList ds
  Map es ->
    CBOR.encodeMapLen (fromIntegral $ length es)
      <> encodeEntries es
  List ds -> encodeList ds
  I i -> encodeInteger i
  B b -> encodeBs b

-- | The same encoding as that of the 'Serialise' instance of lists.
encodeList :: [Data] -> Encoding
encodeList [] = CBOR.encodeListLen 0
encodeList ds = CBOR.encodeListLenIndef <> encodeElements ds
  where
    encodeElements [] = CBOR.encodeBreak
    encodeElements (x : xs) = encodeData x <> encodeElements xs

-- | Encode the entries of a map, without the header.
encodeEntries :: [(Data, Data)] -> Encoding
encodeEntries [] = mempty
encodeEntries ((k, v) : es) = encodeData k <> encodeData v <> encodeEntries es

-- Logic for choosing encoding borrowed from Codec.CBOR.Write

-- | Given an integer, create a 'CBOR.Term' that encodes it, following our size restrictions.
encodeInteger :: Integer -> Encoding
encodeInteger i = case i of
  -- It's less than 64 bytes for sure, so we can just send it off as a normal integer for cborg to
  -- deal with.
  IS _ -> CBOR.encodeInteger i
  -- Otherwise, if it doesn't fit in a Word64, it would be encoded as a bignum anyway, so we
  -- manually do the bignum encoding with a bytestring inside, and since we use bsToTerm, that
  -- bytestring will get chunked up if it's too big.
  -- See Note [Evading the 64-byte limit]
  IP _
    | i <= maxWord -> CBOR.encodeInteger i
    | otherwise -> CBOR.encodeTag 2 <> encodeBs (noinline integerToBytesBE i)
  IN _
    | n <= maxWord -> CBOR.encodeInteger i
    | otherwise -> CBOR.encodeTag 3 <> encodeBs (noinline integerToBytesBE n)
    where
      n = integerComplement i

maxWord :: Integer
maxWord = toInteger (maxBound :: Word64)
{-# NOINLINE maxWord #-}

-- | Given an bytestring, create a 'CBOR.Term' that encodes it, following our size restrictions.
encodeBs :: BS.ByteString -> Encoding
encodeBs b | BS.length b <= 64 = CBOR.encodeBytes b
-- It's a bit tricky to get cborg to emit an indefinite-length bytestring with chunks that we
-- control, so we encode it manually
-- See Note [Evading the 64-byte limit]
encodeBs b = CBOR.encodeBytesIndef <> encodeChunks b <> CBOR.encodeBreak

-- | Encode a 'BS.ByteString' as a sequence of <=64 byte chunks.
encodeChunks :: BS.ByteString -> Encoding
encodeChunks b
  | BS.length b > 64 =
      let (chunk, rest) = BS.splitAt 64 b
       in CBOR.encodeBytes chunk <> encodeChunks rest
encodeChunks b = CBOR.encodeBytes b

{- Note [Definite and indefinite forms of CBOR]
CBOR is annoying and you can have both definite (with a fixed length) and indefinite lists, maps,
etc.

So we have to be careful to handle both cases when decoding. When encoding we mostly don't make
the indefinite kinds, but see Note [Evading the 64-byte limit] for some cases where we do.
-}

{- Note [Decoding Data efficiently]
A cborg 'Decoder' is a function from a continuation to the next instruction for the interpreter, so
running one allocates closures. The definitions below are written such that GHC allocates as few of
them as possible for each node:

- We compile this module with @-fno-full-laziness@. Otherwise GHC floats the continuation for each
  kind of token out of the match on the token type, thus allocating all of them for every node just
  to use one.
- We also compile it with @-fno-cpr-anal@. Otherwise the loops return the pieces of an instruction
  to a wrapper that puts them together, instead of being called in tail position.
- 'decodeDataThen' decodes the most common kinds of nodes in the loop over the elements of a list or
  map, so that no continuation has to be allocated to receive them. 'decodeConstrThen' does the same
  for the arguments of a constructor.
- A list that is known to be indefinite is started with 'CBOR.decodeListLenIndef'. It is much
  cheaper than 'CBOR.decodeListLenOrIndef', whose continuation takes an unboxed length: GHC's
  runtime has no way of applying a function to an unboxed number and a state token at once, so it
  allocates a partial application first. The same goes for a tag, but there is no alternative
  there.
- 'pureStrict' is 'pure' for these decoders. By going through 'CBOR.liftST' it makes the state token
  available where the result is used, and without it GHC allocates a partial application of the
  continuation for every node.
- The elements of a list, and the chunks of a bytestring, are consed onto the result of decoding
  the rest instead of being accumulated in reverse. The continuations hold the elements in the
  meantime, on the heap and not on the stack.
- A constructor index is forced before being stored, or it'd be kept as a thunk. Only an index that
  needs a big integer isn't, because the thunk is the smaller of the two.
- Empty strings, lists and maps, small integers and constructor indices are shared, which saves
  allocations.
-}

-- | Turn a CBOR Term into Data if possible.
decodeData :: Decoder s Data
decodeData = CBOR.peekTokenType >>= notInlined
  where
    -- Otherwise the closure for this continuation refers to several others.
    notInlined tokenType = decodeDataOfType tokenType
    {-# NOINLINE notInlined #-}

-- | Decode a 'Data' object given the type of its first token, which must not have been consumed.
decodeDataOfType :: CBOR.TokenType -> Decoder s Data
decodeDataOfType = \case
  -- These integers are at most 64 *bits*, so certainly less than 64 *bytes*
  CBOR.TypeUInt -> decodeSmallInteger
  CBOR.TypeUInt64 -> decodeSmallInteger
  CBOR.TypeNInt -> decodeSmallInteger
  CBOR.TypeNInt64 -> decodeSmallInteger
  -- See Note [The 64-byte limit]
  CBOR.TypeInteger -> decodeBoundedBigInteger (pureStrict . I)
  -- See Note [The 64-byte limit]
  CBOR.TypeBytes -> decodeBoundedBytes >>= \b -> pureStrict $! bytesData b
  CBOR.TypeBytesIndef -> decodeBoundedBytesIndef >>= pureStrict . B . concatChunks
  CBOR.TypeListLen -> decodeList
  CBOR.TypeListLen64 -> decodeList
  CBOR.TypeListLenIndef -> CBOR.decodeListLenIndef >> decodeElemsIndef >>= pureStrict . List
  CBOR.TypeMapLen -> decodeMap
  CBOR.TypeMapLen64 -> decodeMap
  CBOR.TypeMapLenIndef -> decodeMap
  CBOR.TypeTag -> decodeConstr
  CBOR.TypeTag64 -> decodeConstr
  t -> fail ("Unrecognized value of type " ++ show t)
  where
    decodeSmallInteger = CBOR.decodeInteger >>= \i -> integerDataThen pureStrict i

{-| @decodeDataThen next@ is the same as @decodeData >>= next@, except the most common kinds of
nodes are decoded in place. See Note [Decoding Data efficiently]. -}
decodeDataThen :: (Data -> Decoder s a) -> CBOR.TokenType -> Decoder s a
decodeDataThen next = \case
  CBOR.TypeBytes ->
    CBOR.decodeBytes >>= \b ->
      -- One comparison for a length from 1 to 64. See Note [The 64-byte limit]
      if fromIntegral (BS.length b - 1) < (64 :: Word)
        then next (B b)
        else if BS.null b then next emptyBytes else fail tooManyBytesError
  CBOR.TypeTag -> decodeConstrThen next
  tokenType -> other tokenType
  where
    -- Not inlined, because having these cases above makes it slower to get to the ones above.
    other = \case
      CBOR.TypeUInt -> CBOR.decodeInteger >>= \i -> integerDataThen next i
      CBOR.TypeUInt64 -> CBOR.decodeInteger >>= next . I
      CBOR.TypeNInt -> CBOR.decodeInteger >>= \i -> integerDataThen next i
      CBOR.TypeNInt64 -> CBOR.decodeInteger >>= next . I
      CBOR.TypeInteger -> decodeBoundedBigInteger (next . I)
      tokenType -> decodeDataOfType tokenType >>= next
    {-# NOINLINE other #-}
{-# INLINE decodeDataThen #-}

-- | 'pure' as a primitive action of the decoder. See Note [Decoding Data efficiently].
pureStrict :: a -> Decoder s a
pureStrict x = CBOR.liftST (pure x)
{-# INLINE pureStrict #-}

decodeBoundedBigInteger :: (Integer -> Decoder s a) -> Decoder s a
decodeBoundedBigInteger next = do
  tag <- CBOR.decodeTag
  -- Bignums contain a bytestring as the payload
  bs <-
    CBOR.peekTokenType >>= \case
      CBOR.TypeBytes -> decodeBoundedBytes
      CBOR.TypeBytesIndef -> concatChunks <$> decodeBoundedBytesIndef
      t -> fail ("Bignum must contain a byte string, got: " ++ show t)
  -- Depending on the tag, the bytestring is either a positive or negative integer
  case tag of
    2 -> next $ CBOR.uintegerFromBytes bs
    3 -> next $ CBOR.nintegerFromBytes bs
    t -> fail ("Bignum tag must be one of 2 or 3, got: " ++ show t)
{-# INLINE decodeBoundedBigInteger #-}

decodeBoundedBytesIndef :: Decoder s [BS.ByteString]
decodeBoundedBytesIndef = CBOR.decodeBytesIndef >> decodeBoundedChunks

-- | Decode the chunks of an indefinite-length bytestring, except for empty ones.
decodeBoundedChunks :: Decoder s [BS.ByteString]
decodeBoundedChunks =
  CBOR.decodeBreakOr >>= \stop ->
    if stop
      then pureStrict []
      else
        decodeBoundedBytes >>= \b ->
          if BS.null b
            then decodeBoundedChunks
            else b `consTo` decodeBoundedChunks

-- | The same as 'BS.concat', but faster for one or two chunks.
concatChunks :: [BS.ByteString] -> BS.ByteString
concatChunks = \case
  [b] -> b
  [b1, b2] -> b1 <> b2
  bs -> BS.concat bs

decodeBoundedBytes :: Decoder s BS.ByteString
decodeBoundedBytes = do
  b <- CBOR.decodeBytes
  -- See Note [The 64-byte limit]
  unless (BS.length b <= 64) $ fail tooManyBytesError
  pure b

decodeList :: Decoder s Data
decodeList =
  CBOR.decodeListLenOrIndef >>= \case
    Nothing -> decodeElemsIndef >>= pureStrict . List
    Just 0 -> pureStrict emptyList
    Just n -> decodeElemsN n >>= pureStrict . List

-- | Decode the length and the elements of a list.
decodeListOfData :: Decoder s [Data]
decodeListOfData =
  CBOR.decodeListLenOrIndef >>= \case
    Nothing -> decodeElemsIndef
    Just n -> decodeElemsN n

decodeElemsN :: Int -> Decoder s [Data]
decodeElemsN 0 = pureStrict []
decodeElemsN n = CBOR.peekTokenType >>= decodeDataThen (`consTo` decodeElemsN (n - 1))

decodeElemsIndef :: Decoder s [Data]
decodeElemsIndef =
  CBOR.peekTokenType >>= \case
    CBOR.TypeBreak -> CBOR.decodeBreakOr *> pureStrict []
    tokenType -> decodeDataThen (`consTo` decodeElemsIndef) tokenType

consTo :: x -> Decoder s [x] -> Decoder s [x]
consTo x rest = rest >>= \xs -> pureStrict (x : xs)
{-# INLINE consTo #-}

{-| Not inlined, so that 'decodeDataOfType' is: GHC can't inline all functions that call each other,
and this one is the least common. -}
decodeMap :: Decoder s Data
decodeMap =
  CBOR.decodeMapLenOrIndef >>= \case
    Nothing -> goIndef >>= pureStrict . Map
    Just 0 -> pureStrict emptyMap
    Just n -> goN n >>= pureStrict . Map
  where
    goIndef :: Decoder s [(Data, Data)]
    goIndef =
      CBOR.peekTokenType >>= \case
        CBOR.TypeBreak -> CBOR.decodeBreakOr *> pureStrict []
        tokenType -> decodeDataThen goIndefValue tokenType

    goIndefValue :: Data -> Decoder s [(Data, Data)]
    goIndefValue k =
      CBOR.peekTokenType >>= decodeDataThen (\v -> let !entry = (k, v) in entry `consTo` goIndef)

    goN :: Int -> Decoder s [(Data, Data)]
    goN 0 = pureStrict []
    goN n = CBOR.peekTokenType >>= decodeDataThen (goNValue (n - 1))

    goNValue :: Int -> Data -> Decoder s [(Data, Data)]
    goNValue !m k =
      CBOR.peekTokenType
        >>= decodeDataThen (\v -> let !entry = (k, v) in entry `consTo` goN m)
    -- If inlined, it's inlined as a closure that is allocated for every entry.
    {-# NOINLINE goNValue #-}
{-# NOINLINE decodeMap #-}

-- See Note [CBOR alternative tags] for the encoding scheme.
decodeConstr :: Decoder s Data
decodeConstr = decodeConstrThen pureStrict

-- | @decodeConstrThen next@ is the same as @decodeConstr >>= next@.
decodeConstrThen :: (Data -> Decoder s a) -> Decoder s a
decodeConstrThen next =
  CBOR.decodeTag64 >>= \case
    102 -> decodeConstrExtended next
    t
      | 121 <= t && t < 128 -> decodeArgs $ smallIndex (t - 121)
      | 1280 <= t && t < 1401 -> decodeArgs $ toInteger (t - 1280 + 7)
      | otherwise -> fail ("Unrecognized tag " ++ show t)
  where
    decodeArgs !i = decodeListOfData >>= next . Constr i
{-# INLINE decodeConstrThen #-}

decodeConstrExtended :: (Data -> Decoder s a) -> Decoder s a
decodeConstrExtended next = do
  len <- CBOR.decodeListLenOrIndef
  index <- CBOR.decodeWord64
  -- As a big integer the index would be larger than the thunk.
  i <-
    if index <= fromIntegral (maxBound @Int)
      then pure $! toInteger index
      else pure $ toInteger index
  args <- decodeListOfData
  case len of
    Nothing -> do
      done <- CBOR.decodeBreakOr
      unless done $ fail notTwoElementsError
    Just n -> unless (n == 2) $ fail notTwoElementsError
  next (Constr i args)
{-# INLINE decodeConstrExtended #-}

bytesData :: BS.ByteString -> Data
bytesData b = if BS.null b then emptyBytes else B b
{-# INLINE bytesData #-}

emptyBytes :: Data
emptyBytes = B BS.empty
{-# NOINLINE emptyBytes #-}

emptyList :: Data
emptyList = List []
{-# NOINLINE emptyList #-}

emptyMap :: Data
emptyMap = Map []
{-# NOINLINE emptyMap #-}

{-| 'toInteger' for numbers up to 6, except the results are shared. They have to be top-level
constants for that, because without full laziness GHC doesn't float them out itself. -}
smallIndex :: Word64 -> Integer
smallIndex = \case
  0 -> index0
  1 -> index1
  2 -> index2
  3 -> index3
  4 -> index4
  5 -> index5
  _ -> index6
{-# NOINLINE smallIndex #-}

index0, index1, index2, index3, index4, index5, index6 :: Integer
index0 = 0
index1 = 1
index2 = 2
index3 = 3
index4 = 4
index5 = 5
index6 = 6
{-# NOINLINE index0 #-}
{-# NOINLINE index1 #-}
{-# NOINLINE index2 #-}
{-# NOINLINE index3 #-}
{-# NOINLINE index4 #-}
{-# NOINLINE index5 #-}
{-# NOINLINE index6 #-}

{- The messages are top-level constants, because without full laziness GHC doesn't float them out
itself. -}

tooManyBytesError :: String
tooManyBytesError = "ByteString exceeds 64 bytes"
{-# NOINLINE tooManyBytesError #-}

notTwoElementsError :: String
notTwoElementsError = "Expected exactly two elements"
{-# NOINLINE notTwoElementsError #-}

{-| @integerDataThen next i@ is the same as @next (I i)@, except the 'I' is shared for integers from
-24 to 23, which are the ones that take one byte of input. They are top-level constants for the same
reason as the constructor indices. An array would be a thunk to enter each time. -}
integerDataThen :: (Data -> Decoder s a) -> Integer -> Decoder s a
integerDataThen next = \case
  IS i -> case int2Word# (i +# 24#) of
    0## -> nextShared neg24
    1## -> nextShared neg23
    2## -> nextShared neg22
    3## -> nextShared neg21
    4## -> nextShared neg20
    5## -> nextShared neg19
    6## -> nextShared neg18
    7## -> nextShared neg17
    8## -> nextShared neg16
    9## -> nextShared neg15
    10## -> nextShared neg14
    11## -> nextShared neg13
    12## -> nextShared neg12
    13## -> nextShared neg11
    14## -> nextShared neg10
    15## -> nextShared neg9
    16## -> nextShared neg8
    17## -> nextShared neg7
    18## -> nextShared neg6
    19## -> nextShared neg5
    20## -> nextShared neg4
    21## -> nextShared neg3
    22## -> nextShared neg2
    23## -> nextShared neg1
    24## -> nextShared nat0
    25## -> nextShared nat1
    26## -> nextShared nat2
    27## -> nextShared nat3
    28## -> nextShared nat4
    29## -> nextShared nat5
    30## -> nextShared nat6
    31## -> nextShared nat7
    32## -> nextShared nat8
    33## -> nextShared nat9
    34## -> nextShared nat10
    35## -> nextShared nat11
    36## -> nextShared nat12
    37## -> nextShared nat13
    38## -> nextShared nat14
    39## -> nextShared nat15
    40## -> nextShared nat16
    41## -> nextShared nat17
    42## -> nextShared nat18
    43## -> nextShared nat19
    44## -> nextShared nat20
    45## -> nextShared nat21
    46## -> nextShared nat22
    47## -> nextShared nat23
    _ -> next (I (IS i))
  i -> next (I i)
  where
    -- Not inlined, or there would be a copy of it for each of the shared integers.
    nextShared d = next d
    {-# NOINLINE nextShared #-}
{-# INLINE integerDataThen #-}

neg24
  , neg23
  , neg22
  , neg21
  , neg20
  , neg19
  , neg18
  , neg17
  , neg16
  , neg15
  , neg14
  , neg13
  , neg12
  , neg11
  , neg10
  , neg9
  , neg8
  , neg7
  , neg6
  , neg5
  , neg4
  , neg3
  , neg2
  , neg1
  , nat0
  , nat1
  , nat2
  , nat3
  , nat4
  , nat5
  , nat6
  , nat7
  , nat8
  , nat9
  , nat10
  , nat11
  , nat12
  , nat13
  , nat14
  , nat15
  , nat16
  , nat17
  , nat18
  , nat19
  , nat20
  , nat21
  , nat22
  , nat23
    :: Data
neg24 = I (-24)
neg23 = I (-23)
neg22 = I (-22)
neg21 = I (-21)
neg20 = I (-20)
neg19 = I (-19)
neg18 = I (-18)
neg17 = I (-17)
neg16 = I (-16)
neg15 = I (-15)
neg14 = I (-14)
neg13 = I (-13)
neg12 = I (-12)
neg11 = I (-11)
neg10 = I (-10)
neg9 = I (-9)
neg8 = I (-8)
neg7 = I (-7)
neg6 = I (-6)
neg5 = I (-5)
neg4 = I (-4)
neg3 = I (-3)
neg2 = I (-2)
neg1 = I (-1)
nat0 = I 0
nat1 = I 1
nat2 = I 2
nat3 = I 3
nat4 = I 4
nat5 = I 5
nat6 = I 6
nat7 = I 7
nat8 = I 8
nat9 = I 9
nat10 = I 10
nat11 = I 11
nat12 = I 12
nat13 = I 13
nat14 = I 14
nat15 = I 15
nat16 = I 16
nat17 = I 17
nat18 = I 18
nat19 = I 19
nat20 = I 20
nat21 = I 21
nat22 = I 22
nat23 = I 23
