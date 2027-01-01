{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE CPP #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE MultiWayIf #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE UnboxedTuples #-}
{-# LANGUAGE UnliftedDatatypes #-}
{-# OPTIONS_GHC -fno-cpr-anal #-}

{-| A specialised CBOR parser for 'Data' that has all of its input at hand.
See Note [Parsing Data directly]. -}
module PlutusCore.Data.Decode
  ( decodeDataFull
  , decodeDataPrefix
  ) where

#include "MachDeps.h"

#if WORD_SIZE_IN_BITS < 64
import PlutusCore.Data (Data (..), decodeData)

import Codec.CBOR.Read (deserialiseFromBytes)
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.ByteString.Lazy qualified as BSL
#else
import PlutusCore.Data (Data (..))

import Codec.CBOR.Magic
  ( grabWord16
  , grabWord32
  , grabWord64
  , grabWord8
  , uintegerFromBytes
  )
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.ByteString.Internal qualified as BSI
import Data.ByteString.Unsafe qualified as BSU
import Data.Foldable (for_)
import Data.Primitive.SmallArray (SmallArray (..), createSmallArray, writeSmallArray)
import Data.Word (Word8)
import Foreign.Marshal.Utils (copyBytes)
import Foreign.Storable (pokeByteOff)
import GHC.Exts
import GHC.ForeignPtr (ForeignPtr (..), ForeignPtrContents)
import GHC.Num (Integer (IS), integerComplement)
#endif

{- Note [Parsing Data directly]
The ordinary decoder of 'Data' runs on cborg's 'Codec.CBOR.Decoding.Decoder', which allocates a
closure for every token and has it interpreted. That is what allows for decoding from a stream and
for being used within other decoders. When all of the bytes are at hand, they can be read directly,
which is what 'decodeDataFull' and 'decodeDataPrefix' do.

There is one definition of what a valid 'Data' object is, and it is the ordinary decoder. This
parser must accept exactly the same bytes and return the same value for them. In particular, any
change to the ordinary decoder has to be made here as well. Callers may rely on 'Nothing' meaning
that the ordinary decoder fails too. They only need that one for getting an error message.

The parser needs 64-bit words. On other platforms the same functions run the ordinary decoder
instead, which is decided at compile time.

The parsers take the 'Input', the initial byte of the data item or the number of elements, if the
caller knows that already, and the current position. They return the position after what they have
parsed together with the result, or a null pointer on failure, see 'noResult'. The result of a
failed parser must not be matched on, not even together with the check for that, because matching
evaluates 'noResult'.

The result is evaluated, except for integers that don't fit into an 'Int' and bytestrings that have
to be put together from several chunks. Their bytes have been checked, but the work is only done
when they are used, the same as in the ordinary decoder. What refers to
the buffer are bytestrings, which are slices of it, and the bytes to make big integers and joined
bytestrings of. All of them keep it alive. Outside of the parsers, that takes a 'ByteString', an
address isn't enough.

Every read must be preceded by a check against the end of the buffer.
-}

{- Note [Sharing small Data]
The smallest objects are shared, which saves allocations: empty bytestrings, lists and maps,
constructors with the tags 121 to 127 without arguments, integers from -256 to 255,
bytestrings of a single byte, and lists of an integer from -24 to 23.

Sharing only saves memory, so not all encodings of these objects have to lead to it. Those of a
definite length in the shortest form do, except where an object is built in 'parseRepeated' or
'stringItems' anyway. A list is also only shared if the header of the integer is a single byte.

What takes a single byte, and a list of that, is a top-level constant, see 'smallAs'. The others are
in 'smallObjects', which is only built when one of them is needed.
-}

{- Note [Parsing repeated items]
A long list or map often has the same item many times in a row. The encoding of an item determines
where it ends, so if the bytes after an item are the same as those of the item, they stand for the
same item again. 'parseRepeated' compares them instead of parsing them, and the result has the same
object in all of those places.

It compares one item at first, and twice as many after every match, because those before are known
to be the same. When a comparison fails, it goes on with halves of that block, to find where the
repetition ends. The block that failed isn't larger than what has matched before, or than one item,
and the halves add up to at most its size, so the work is linear in the size of what is skipped plus
one item. An item of more than 128 bytes is never compared, so at each nesting level that adds at
most 128 bytes per item.

Looking for repetitions costs more than it saves if there are none or if they are short. After four
items that don't repeat at least 8 times, the rest is parsed in the ordinary way.
-}

{-| Decode all of the given bytes as a single 'Data' object. Returns 'Nothing' if the ordinary
decoder would fail or if there is anything after the object. See Note [Parsing Data directly]. -}
decodeDataFull :: ByteString -> Maybe Data
decodeDataFull bytes = decodeDataWith (== BS.length bytes) bytes
{-# INLINE decodeDataFull #-}

-- | Like 'decodeDataFull', except that anything may follow after the object.
decodeDataPrefix :: ByteString -> Maybe Data
decodeDataPrefix = decodeDataWith (const True)
{-# INLINE decodeDataPrefix #-}

{-| Parse the 'Data' object that the given bytes start with, provided that its size in bytes is
accepted by the given function. -}
decodeDataWith :: (Int -> Bool) -> ByteString -> Maybe Data
#if WORD_SIZE_IN_BITS < 64
decodeDataWith acceptsSize bytes =
  case deserialiseFromBytes decodeData $ BSL.fromStrict bytes of
    Right (rest, d)
      | acceptsSize (BS.length bytes - fromIntegral (BSL.length rest)) -> Just d
    _ -> Nothing
#else
decodeDataWith acceptsSize (BSI.BS fp@(ForeignPtr p c) (I# n))
  | env <- Input (plusAddr# p n) c =
      BSI.accursedUnutterablePerformIO $ BSI.unsafeWithForeignPtr fp $ \_ ->
        case parseStart env p of
          (# q, d #)
            | hasFailed q -> pure Nothing
            | acceptsSize (I# (minusAddr# q p)) -> pure $ Just d
            | otherwise -> pure Nothing
{-# INLINE decodeDataWith #-}

{-| Parse the outermost object. The size of a list or map of an indefinite length isn't known, but
here it's at most what is left of the input, so it's worth looking for repeated items in it. -}
parseStart :: Input -> Addr# -> (# Addr#, Data #)
parseStart env p = withHead env p $ \h -> parseWith True False env h p (\q d -> (# q, d #))
{-# INLINE parseStart #-}

-- | Parse a 'Data' object.
parseOne :: Input -> Addr# -> (# Addr#, Data #)
parseOne env p = withHead env p $ \h -> parseDataThen env h p (\q d -> (# q, d #))
{-# NOINLINE parseOne #-}

{-| What stays the same during parsing. It's unlifted, because otherwise GHC generates code for
evaluating it in every parser, which takes time for small inputs in particular. -}
type Input :: UnliftedType
data Input
  = Input
      Addr#
      -- ^ The end of the buffer.
      ForeignPtrContents
      -- ^ Keeps the buffer alive. A part of every bytestring in the result.

-- | Whether a parser that returned this position has failed.
hasFailed :: Addr# -> Bool
hasFailed q = isTrue# (eqAddr# q nullAddr#)
{-# INLINE hasFailed #-}

-- | What a parser returns together with a null pointer if it fails. It must not be used.
noResult :: a
noResult = error "PlutusCore.Data.Decode: used the result of a failed parser"
{-# NOINLINE noResult #-}

{-| The initial byte of the data item at the given position. At the end of the buffer it's 0x1C,
which is not a valid initial byte, so there is no need to handle the end separately. -}
peekHead :: Input -> Addr# -> Word#
peekHead (Input end _) p = case ltAddr# p end of
  1# -> word8ToWord# (indexWord8OffAddr# p 0#)
  _ -> 0x1c##
{-# INLINE peekHead #-}

-- | Go on with the initial byte at the given position, or fail at the end of the buffer.
withHead :: Input -> Addr# -> (Word# -> (# Addr#, r #)) -> (# Addr#, r #)
withHead (Input end _) p k = case ltAddr# p end of
  1# -> k (word8ToWord# (indexWord8OffAddr# p 0#))
  _ -> (# nullAddr#, noResult #)
{-# INLINE withHead #-}

{-| Parse a 'Data' object given its initial byte and go on with the position after it and the
object. Failures return right away. -}
parseDataThen :: Input -> Word# -> Addr# -> (Addr# -> Data -> (# Addr#, r #)) -> (# Addr#, r #)
parseDataThen = parseWith False False
{-# INLINE parseDataThen #-}

{-| 'parseDataThen' for special positions. The first argument says whether this is the outermost
object, see 'parseStart'. The second one says whether at least 66 bytes are left from the given
position on. That's enough for a bytestring of up to 64 bytes with its header, and for the header of
anything else that is read here, so those checks against the end of the buffer are left out. Longer
objects are parsed by other functions, which have their own checks. -}
parseWith
  :: Bool -> Bool -> Input -> Word# -> Addr# -> (Addr# -> Data -> (# Addr#, r #)) -> (# Addr#, r #)
parseWith root room env@(Input end c) h p ok
  -- The two forms used by the encoder for definite byte strings share
  -- the slice operation. They differ by just one extra length byte.
  | isTrue# (leWord# short 24##) = case short of
      0## -> let !d = B BS.empty in ok p1 d
      1##
        | room || isTrue# (ltAddr# p1 end)
        , !d <- shared (512# +# word2Int# (word8ToWord# (indexWord8OffAddr# p1 0#))) ->
            ok (plusAddr# p1 1#) d
      24## -> case room || isTrue# (ltAddr# p1 end) of
        True
          | m <- word8ToWord# (indexWord8OffAddr# p1 0#)
          , isTrue# (leWord# m 64##) ->
              slice (plusAddr# p 2#) (word2Int# m)
        _ -> (# nullAddr#, noResult #)
      m -> slice p1 (word2Int# m)
  -- The only accepted tags in a two-byte header are 102 and 121..127.
  -- All of them require the header of a list to follow.
  | isTrue# (eqWord# h 0xd8##) =
      case room || isTrue# (ltAddr# p2 end) of
        False -> (# nullAddr#, noResult #)
        True
          | !(W# both) <- fromIntegral (grabWord16 (Ptr p1)) -> case both of
              -- The most common headers: the constructors 0 and 1 with an indefinite or empty list.
              0x799f## -> check (parseListIndef env p3) (Constr 0)
              0x7a9f## -> check (parseListIndef env p3) (Constr 1)
              0x7980## -> let !d = Constr 0 [] in ok p3 d
              0x7a80## -> let !d = Constr 1 [] in ok p3 d
              _
                | t <- uncheckedShiftRL# both 8#
                , i <- minusWord# t 121## ->
                    if
                      | isTrue# (ltWord# i 7##) ->
                          check (parseConstr env i (and# both 0xff##) p2) (\d -> d)
                      | isTrue# (eqWord# t 102##) -> check (parseConstrExtended env p2) (\d -> d)
                      | otherwise -> (# nullAddr#, noResult #)
  | otherwise = case uncheckedShiftRL# h 5# of
      0##
        | isTrue# (ltWord# h 24##) -> let !d = tinyInteger h in ok p1 d
      0## -> case parseArgument env h p of
        (# q, w #)
          | hasFailed q -> (# nullAddr#, noResult #)
          | isTrue# (ltWord# w 24##) -> let !d = tinyInteger w in ok q d
          -- An integer that needs an allocation of its own is only built when it's used, see
          -- Note [Parsing Data directly].
          | isTrue# (ltWord# w 256##), !d <- shared (256# +# word2Int# w) -> ok q d
          | isTooLong w -> ok q (I (toInteger (W# w)))
          | otherwise -> ok q (I (IS (word2Int# w)))
      1##
        | isTrue# (ltWord# h 0x38##) -> let !d = tinyInteger h in ok p1 d
      1## -> case parseArgument env h p of
        (# q, w #)
          | hasFailed q -> (# nullAddr#, noResult #)
          | isTrue# (ltWord# w 24##) -> let !d = tinyInteger (plusWord# w 32##) in ok q d
          | isTrue# (ltWord# w 256##), !d <- shared (255# -# word2Int# w) -> ok q d
          | isTooLong w -> ok q (I (integerComplement (toInteger (W# w))))
          | otherwise -> ok q (I (IS (notI# (word2Int# w))))
      2## -> case parseBytes env h p of
        (# q, b #)
          | hasFailed q -> (# nullAddr#, noResult #)
          | otherwise -> ok q (B b)
      4## -> case h of
        0x80## -> let !d = List [] in ok p1 d
        0x81## -> withHead env p1 $ \x ->
          if isTrue# (ltWord# (and# x 0xdf##) 24##)
            then let !d = smallAs (\i -> List [i]) x in ok (plusAddr# p1 1#) d
            else check (parseSingle env x p1) List
        0x9f##
          | longRoot ->
              check (parseRepeated env (-1#) p1 parseOne (\e _ t -> parseListIndef e t)) List
        _
          | isTrue# (ltWord# h 0x98##) ->
              check (parseListN env (word2Int# (minusWord# h 0x80##)) p1) List
        _ -> check (parseList env p) List
      5## -> case h of
        0xa0## -> let !d = Map [] in ok p1 d
        0xbf##
          | longRoot ->
              check (parseRepeated env (-1#) p1 parsePair (\e _ t -> parseEntriesIndef e t)) Map
        0xbf## -> check (parseEntriesIndef env p1) Map
        _ | isTrue# (ltWord# h 0xb8##) -> check (parseEntriesN env (word2Int# h -# 160#) p1) Map
        _ -> case parseArgument env h p of
          -- If that has failed, this is 0 entries at a null pointer, so it's a failure too.
          (# q, n #)
            | isTooLong n -> (# nullAddr#, noResult #)
            | otherwise -> check (parseManyEntries env (word2Int# n) q) Map
      6## -> check (parseTagged env h p) (\d -> d)
      _ -> (# nullAddr#, noResult #)
  where
    p1 = plusAddr# p 1#
    p2 = plusAddr# p 2#
    p3 = plusAddr# p 3#
    short = minusWord# h 0x40##
    longRoot = root && isTrue# (minusAddr# end p1 >=# 128#)
    slice q n
      | room || isTrue# (n <=# minusAddr# end q) =
          ok (plusAddr# q n) (B (BSI.BS (ForeignPtr q c) (I# n)))
      | otherwise = (# nullAddr#, noResult #)
    {-# INLINE slice #-}
    check r f = case r of
      (# q, x #)
        | hasFailed q -> (# nullAddr#, noResult #)
        | otherwise -> let !d = f x in ok q d
    {-# INLINE check #-}
{-# INLINE parseWith #-}

{-| Parse a data item with any tag, given its initial byte. This isn't a part of 'parseDataThen',
because there are several copies of that and most of the tags take the shortcut there. -}
parseTagged :: Input -> Word# -> Addr# -> (# Addr#, Data #)
parseTagged env@(Input end c) h p
  -- cborg only takes the shortest form of these two tags for a big integer
  | isTrue# (leWord# (minusWord# h 0xc2##) 1##) =
      let q = plusAddr# p 1#
          x = peekHead env q
          m = minusWord# x 0x40##
          n = word2Int# m
          start = plusAddr# q 1#
       in if isTrue# (leWord# m 23##)
            then
              if isTrue# (n ># minusAddr# end start)
                then (# nullAddr#, noResult #)
                else
                  let !d = bigInteger (BSI.BS (ForeignPtr start c) (I# n))
                   in (# plusAddr# start n, d #)
            else case parseBytes env x q of
              (# r, b #)
                | hasFailed r -> (# nullAddr#, noResult #)
                | otherwise -> let !d = bigInteger b in (# r, d #)
  | otherwise = case parseArgument env h p of
      (# q, t #)
        -- See Note [CBOR alternative tags] in "PlutusCore.Data"
        | isTrue# (ltWord# (minusWord# t 121##) 7##) ->
            parseConstr env (minusWord# t 121##) (peekHead env q) q
        | isTrue# (ltWord# (minusWord# t 1280##) 121##) ->
            let !i = IS (word2Int# (minusWord# t 1273##))
             in case parseList env q of (# r, xs #) -> (# r, Constr i xs #)
        | isTrue# (eqWord# t 102##) -> parseConstrExtended env q
        | otherwise -> (# nullAddr#, noResult #)
  where
    bigInteger b
      | isTrue# (eqWord# h 0xc2##) = I (uintegerFromBytes b)
      | otherwise = I (integerComplement (uintegerFromBytes b))

{-| Parse the argument of the data item with the given initial byte at the given position. The
argument is either in the low 5 bits of that byte or follows it, and the values 28 to 31 don't
stand for any. On failure the argument is 0. -}
parseArgument :: Input -> Word# -> Addr# -> (# Addr#, Word# #)
parseArgument (Input end _) h p = case and# h 0x1f## of
  24## | has 2#, !(W# w) <- fromIntegral (grabWord8 (Ptr p1)) -> (# plusAddr# p 2#, w #)
  25## | has 3#, !(W# w) <- fromIntegral (grabWord16 (Ptr p1)) -> (# plusAddr# p 3#, w #)
  26## | has 5#, !(W# w) <- fromIntegral (grabWord32 (Ptr p1)) -> (# plusAddr# p 5#, w #)
  27## | has 9#, !(W# w) <- fromIntegral (grabWord64 (Ptr p1)) -> (# plusAddr# p 9#, w #)
  a
    | isTrue# (ltWord# a 24##) -> (# p1, a #)
    | otherwise -> (# nullAddr#, 0## #)
  where
    p1 = plusAddr# p 1#
    has n = isTrue# (minusAddr# end p >=# n)
{-# INLINE parseArgument #-}

-- | Whether a length doesn't fit into an 'Int'. The ordinary decoder rejects those.
isTooLong :: Word# -> Bool
isTooLong n = isTrue# (word2Int# n <# 0#)
{-# INLINE isTooLong #-}

-- | Parse a bytestring of either form, given its initial byte.
parseBytes :: Input -> Word# -> Addr# -> (# Addr#, ByteString #)
parseBytes env h p = case h of
  0x5f## -> parseChunks env (plusAddr# p 1#)
  _ -> parseChunk env h p
{-# INLINE parseBytes #-}

{-| Parse a bytestring of a definite length, given its initial byte.
See Note [The 64-byte limit] in "PlutusCore.Data". -}
parseChunk :: Input -> Word# -> Addr# -> (# Addr#, ByteString #)
parseChunk env@(Input end c) h p
  | isTrue# (gtWord# (minusWord# h 0x40##) 0x1b##) = (# nullAddr#, noResult #)
  | otherwise = case parseArgument env h p of
      (# q, n #)
        | isTrue# (gtWord# n 64##) || isTrue# (word2Int# n ># minusAddr# end q) ->
            (# nullAddr#, noResult #)
        | otherwise -> (# plusAddr# q (word2Int# n), BSI.BS (ForeignPtr q c) (I# (word2Int# n)) #)
{-# INLINE parseChunk #-}

-- | Parse the chunks of a bytestring of an indefinite length up to and including the end marker.
parseChunks :: Input -> Addr# -> (# Addr#, ByteString #)
parseChunks env@(Input finish c) start = case size 0# start of
  (# q, n #)
    | hasFailed q -> (# nullAddr#, noResult #)
    | isTrue# (n ==# 0#) -> let !b = BS.empty in (# q, b #)
    | otherwise -> contents q n start
  where
    -- Adds up the sizes of the chunks. All of them but the last usually have the same size. For the
    -- common headers, 'run' goes on to the next chunk as long as it fits into the input and has the
    -- same header, which has been checked already.
    size :: Int# -> Addr# -> (# Addr#, Int# #)
    size n p = case peekHead env p of
      0xff## -> (# plusAddr# p 1#, n #)
      h
        | m <- minusWord# h 0x40##
        , isTrue# (ltWord# m 24##) ->
            run 1# (word2Int# m) $ \s ->
              isTrue# (eqWord# h (word8ToWord# (indexWord8OffAddr# s 0#)))
      0x58##
        | isTrue# (minusAddr# finish p >=# 2#)
        , len <- indexWord8OffAddr# p 1#
        , m <- word8ToWord# len
        , isTrue# (leWord# m 64##) ->
            run 2# (word2Int# m) $ \s ->
              isTrue# (eqWord# (word8ToWord# (indexWord8OffAddr# s 0#)) 0x58##)
                && isTrue# (eqWord8# (indexWord8OffAddr# s 1#) len)
        | otherwise -> (# nullAddr#, 0# #)
      h -> case parseChunk env h p of
        (# q, b #)
          | hasFailed q -> (# nullAddr#, 0# #)
          | !(I# m) <- BS.length b -> size (n +# m) q
      where
        run header m matches
          | isTrue# (step ># minusAddr# finish p) = (# nullAddr#, 0# #)
          | otherwise =
              let lastStart = plusAddr# finish (negateInt# step)
                  more s
                    | isTrue# (leAddr# s lastStart), matches s = more (plusAddr# s step)
                    | otherwise =
                        let count = quotInt# (minusAddr# s p) step
                         in size (n +# count *# m) s
               in more (plusAddr# p step)
          where
            step = header +# m
        {-# INLINE run #-}

    -- A single chunk that isn't empty is the result itself. Putting several of them together is
    -- left until the bytes are used.
    contents end n p = case checkedChunk (plusAddr# end (-1#)) p of
      (# q, 0# #) -> contents end n q
      (# q, m #)
        | isTrue# (m ==# n) -> (# end, BSI.BS (ForeignPtr q c) (I# n) #)
        | otherwise ->
            let !chunks = BSI.BS (ForeignPtr p c) (I# (minusAddr# end p -# 1#))
             in (# end, joinChunks (I# n) chunks #)

{-| Put together chunks that have been checked, given the sum of their sizes. Not doing that in
'parseChunks' saves making a list of them, which is several times more expensive. -}
joinChunks :: Int -> ByteString -> ByteString
joinChunks (I# n) (BSI.BS chunks (I# len)) =
  BSI.unsafeCreate (I# n) $ \(Ptr to0) -> BSI.unsafeWithForeignPtr chunks $ \(Ptr start) ->
    let end = plusAddr# start len
        toEnd = plusAddr# to0 n
        -- This runs when the string is used. The bytes can only have changed since the check if
        -- someone broke the rules of 'ByteString', but that must not make us write beyond the new
        -- string or leave a part of it uninitialised.
        go p to
          | isTrue# (ltAddr# p end)
          , (# q, m #) <- checkedChunk end p
          , isTrue# (leAddr# (plusAddr# q m) end)
          , isTrue# (leAddr# (plusAddr# to m) toEnd) = do
              copyBytes (Ptr to) (Ptr q :: Ptr Word8) (I# m)
              go (plusAddr# q m) (plusAddr# to m)
          | isTrue# (eqAddr# p end), isTrue# (eqAddr# to toEnd) = pure ()
          | otherwise = inputChanged
     in go start to0

inputChanged :: IO a
inputChanged = error "PlutusCore.Data.Decode: the input was changed after it had been decoded"
{-# NOINLINE inputChanged #-}

{-| Where the contents of a chunk that has been checked start and their size. That takes a single
byte, so if it isn't a part of the initial byte, it's the last one of the 1, 2, 4 or 8 that follow.
The chunks up to the given end are followed by an end marker, so there is always one more byte to
read. If the bytes have changed since the check, the result is wrong, but the size isn't negative
and nothing further away is read. -}
checkedChunk :: Addr# -> Addr# -> (# Addr#, Int# #)
checkedChunk end p = case word8ToWord# (indexWord8OffAddr# p 0#) of
  0x58## -> (# plusAddr# p 2#, byteAt (plusAddr# p 1#) #)
  h
    | isTrue# (ltWord# h 0x58##) -> (# plusAddr# p 1#, word2Int# (and# h 0x1f##) #)
    | q <- plusAddr# p (1# +# uncheckedIShiftL# 1# (word2Int# (and# h 3##)))
    , isTrue# (leAddr# q end) ->
        (# q, byteAt (plusAddr# q (-1#)) #)
    | otherwise -> (# plusAddr# end 1#, 0# #)
  where
    byteAt q = word2Int# (word8ToWord# (indexWord8OffAddr# q 0#))
{-# INLINE checkedChunk #-}

-- | Parse a list of either form.
parseList :: Input -> Addr# -> (# Addr#, [Data] #)
parseList env p = case peekHead env p of
  0x9f## -> parseListIndef env (plusAddr# p 1#)
  h
    | n <- minusWord# h 0x80##
    , isTrue# (ltWord# n 24##) ->
        parseListN env (word2Int# n) (plusAddr# p 1#)
  h
    | isTrue# (gtWord# (minusWord# h 0x80##) 0x1b##) -> (# nullAddr#, noResult #)
    | otherwise -> case parseArgument env h p of
        (# q, n #)
          | isTooLong n -> (# nullAddr#, noResult #)
          | otherwise -> parseManyItems env (word2Int# n) q

-- These two aren't inlined, to keep them out of the loops for small items.

-- | 'parseEntriesN' for maps that may be long.
parseManyEntries :: Input -> Int# -> Addr# -> (# Addr#, [(Data, Data)] #)
parseManyEntries env n p = parseRepeated env n p parsePair parseEntriesN
{-# NOINLINE parseManyEntries #-}

-- | 'parseListN' for lists that may be long.
parseManyItems :: Input -> Int# -> Addr# -> (# Addr#, [Data] #)
parseManyItems env n p = parseRepeated env n p parseOne stringItems
{-# NOINLINE parseManyItems #-}

{-| 'parseListN' for lists that may start with bytestrings of the same length. That's common even if
their contents differ. In this case it's enough to check the headers first, and then the list is
built from its end, which takes no stack. Only sizes from 2 to 23 are handled here: smaller strings
are shared, and longer ones have another kind of header. The first item that is different and all
after it are left to 'parseListN'. -}
stringItems :: Input -> Int# -> Addr# -> (# Addr#, [Data] #)
stringItems env@(Input end c) n start
  | isTrue# (n >=# 2#)
  , h <- peekHead env start
  , isTrue# (ltWord# (minusWord# h 0x42##) 22##) =
      let width = word2Int# h -# 63#
          len = width -# 1#
          back p !xs
            | isTrue# (eqAddr# p start) = xs
            | q <- plusAddr# p (negateInt# width)
            , !b <- BSI.BS (ForeignPtr (plusAddr# q 1#) c) (I# len)
            , !x <- B b =
                back q (x : xs)
          loop p k
            | isTrue# (k ># 0#)
            , isTrue# (width <=# minusAddr# end p)
            , isTrue# (eqWord# (word8ToWord# (indexWord8OffAddr# p 0#)) h) =
                loop (plusAddr# p width) (k -# 1#)
            | otherwise = case parseListN env k p of
                (# q, xs #)
                  | hasFailed q -> (# nullAddr#, noResult #)
                  | otherwise -> let !ys = back p xs in (# q, ys #)
       in loop start n
  | otherwise = parseListN env n start

{-| Parse the given number of items, or with -1 those up to the end marker. The arguments are the
parser of an item, which is an entry in the case of a map, and the ordinary parser for the rest of
them, which also takes care of the end marker. That can't be the start of an item, so it's never
taken for a repetition. See Note [Parsing repeated items]. -}
parseRepeated
  :: Input
  -> Int#
  -> Addr#
  -> (Input -> Addr# -> (# Addr#, a #))
  -> (Input -> Int# -> Addr# -> (# Addr#, [a] #))
  -> (# Addr#, [a] #)
parseRepeated env@(Input end c) n start item more
  | isTrue# (n >=# 0#), isTrue# (n <# 24#) = more env n start
  | otherwise = go 4# n start
  where
    go tries k p
      | isTrue# (tries ==# 0#) = more env k p
      | isTrue# (k >=# 0#) = if isTrue# (k <# 24#) then more env k p else begin tries k p
      | isTrue# (minusAddr# end p <# 128#) || isTrue# (eqWord# (peekHead env p) 0xff##) =
          more env k p
      | otherwise = begin tries k p

    begin tries k p = case item env p of
      (# q, x #)
        | hasFailed q -> (# nullAddr#, noResult #)
        -- Without an end marker the parser would fail in the end, so it's better to know now. This
        -- is only done once per input, after the first item. The end marker is usually the last
        -- byte, but something else may follow the object.
        | isTrue# (k <# 0#)
        , isTrue# (eqAddr# p start)
        , rest <- bytes q (minusAddr# end q)
        , BS.null rest || (BS.last rest /= 0xff && not (BS.elem 0xff rest)) ->
            (# nullAddr#, noResult #)
        | otherwise -> case runLength k p q of
            (# r, count #)
              | remaining <- if isTrue# (k <# 0#) then k else k -# count
              , budget <- if isTrue# (count <# 8#) then tries -# 1# else 4# ->
                  case go budget remaining r of
                    (# s, xs #)
                      | hasFailed s -> (# nullAddr#, noResult #)
                      | otherwise -> let !ys = copies count x xs in (# s, ys #)

    -- How often the item between the two positions is repeated, including itself, and the position
    -- after that. It's at most as often as there are items left and as fits into the input, so
    -- nothing after the end is compared.
    runLength k p q
      | isTrue# (width ># 128#) = (# q, 1# #)
      | otherwise = grow 1# q
      where
        width = minusAddr# q p
        fit = quotInt# (minusAddr# end p) width
        limit = if isTrue# (k <# 0#) || isTrue# (fit <# k) then fit else k
        grow count r
          | isTrue# (count ==# limit) = (# r, count #)
          | otherwise =
              let left = limit -# count
                  block = if isTrue# (left <# count) then left else count
                  len = block *# width
               in if bytes p len == bytes r len
                    then grow (count +# block) (plusAddr# r len)
                    else finish count r block

        -- One of the items in the block is different. This finds the first one.
        finish count r block
          | isTrue# (block <=# 1#) = (# r, count #)
          | half <- uncheckedIShiftRL# block 1#
          , len <- half *# width =
              if bytes p len == bytes r len
                then finish (count +# half) (plusAddr# r len) (block -# half)
                else finish count r half
    bytes p len = BSI.BS (ForeignPtr p c) (I# len)
    copies 0# _ !xs = xs
    copies k x !xs = copies (k -# 1#) x (x : xs)
{-# INLINE parseRepeated #-}

parsePair :: Input -> Addr# -> (# Addr#, (Data, Data) #)
parsePair env p = case parseOne env p of
  (# q, key #)
    | hasFailed q -> (# nullAddr#, noResult #)
    | otherwise -> case parseOne env q of (# r, val #) -> (# r, (key, val) #)

{-| Parse the only element left of a list, given its initial byte. If that is again a list of a
single element, or a constructor with a single argument, the headers of all such objects that are
nested directly in each other are counted first. The objects are then built from the inside out,
which takes no stack. This is only done for headers that are the same and have a definite length,
so nothing follows after the innermost object. -}
parseSingle :: Input -> Word# -> Addr# -> (# Addr#, [Data] #)
parseSingle env@(Input end _) h start =
  case h of
    0x81## -> lists (plusAddr# start 1#)
    0xd8##
      | isTrue# (minusAddr# end start >=# 3#)
      , !(W# w) <- fromIntegral (grabWord16 (Ptr (plusAddr# start 1#)))
      , isTrue# (eqWord# (and# w 255##) 0x81##)
      , i <- minusWord# (uncheckedShiftRL# w 8#) 121##
      , isTrue# (ltWord# i 7##) ->
          tags w (plusAddr# start 3#) 1# (IS (word2Int# i))
    _ -> parseDataThen env h start $ \q x -> (# q, [x] #)
  where
    -- Counts the headers of lists.
    lists p = withHead env p $ \case
      0x81## -> lists (plusAddr# p 1#)
      x
        -- The innermost list is shared, see Note [Sharing small Data].
        | isTrue# (ltWord# (and# x 0xdf##) 24##)
        , !d <- smallList x
        , !ys <- wrap List (minusAddr# p start -# 1#) [d] ->
            (# plusAddr# p 1#, ys #)
        | otherwise -> finish List (minusAddr# p start) x p
    -- Counts the headers of constructors with the index i. The two bytes after the first one are t.
    tags t p n i
      | isTrue# (minusAddr# end p >=# 3#)
      , isTrue# (eqWord# (word8ToWord# (indexWord8OffAddr# p 0#)) 0xd8##)
      , !(W# w) <- fromIntegral (grabWord16 (Ptr (plusAddr# p 1#)))
      , isTrue# (eqWord# t w) =
          tags t (plusAddr# p 3#) (n +# 1#) i
      | otherwise = withHead env p $ \x -> finish (Constr i) n x p
    finish f n x p = case parseSingle env x p of
      (# q, xs #)
        | hasFailed q -> (# nullAddr#, noResult #)
        | otherwise -> let !ys = wrap f n xs in (# q, ys #)
    {-# INLINE finish #-}
    -- Puts the elements into the given number of nested objects.
    wrap f = go
      where
        go 0# !xs = xs
        go k !xs = go (k -# 1#) [f xs]
    {-# INLINE wrap #-}
{-# NOINLINE parseSingle #-}

-- | Parse the given number of elements of a list.
parseListN :: Input -> Int# -> Addr# -> (# Addr#, [Data] #)
parseListN _ 0# p = (# p, [] #)
-- Not needed for being correct, but it saves going back to the stack for the last element.
parseListN env 1# p = withHead env p $ \h -> parseSingle env h p
parseListN env n p = withHead env p $ \h -> parseDataThen env h p $ \q x ->
  case parseListN env (n -# 1#) q of (# r, xs #) -> (# r, x : xs #)

-- | Parse the elements of a list up to and including the end marker.
parseListIndef :: Input -> Addr# -> (# Addr#, [Data] #)
parseListIndef env p = withHead env p $ \case
  0xff## -> (# plusAddr# p 1#, [] #)
  h -> parseDataThen env h p $ \q x ->
    case parseListIndef env q of (# r, xs #) -> (# r, x : xs #)

-- | Parse the given number of entries of a map.
parseEntriesN :: Input -> Int# -> Addr# -> (# Addr#, [(Data, Data)] #)
parseEntriesN _ 0# p = (# p, [] #)
parseEntriesN env@(Input end c) n p
  -- A bytestring of up to 23 bytes takes 24 with its header, and one of up to 64 bytes takes 66. So
  -- when 90 bytes are left, a short key and most values can be read without any further checks.
  -- Shorter keys are shared, which the general case does.
  | isTrue# (minusAddr# end p <# 90#) = parseEntriesTail env n p
  | a <- minusWord# (byte p) 0x40##
  , isTrue# (ltWord# (minusWord# a 2##) 22##) =
      let keyStart = plusAddr# p 1#
          keyLen = word2Int# a
          !key = B (BSI.BS (ForeignPtr keyStart c) (I# keyLen))
          q = plusAddr# keyStart keyLen
          h = byte q
       in parseWith False True env h q $ \r x -> more r key x
  | otherwise = parseEntryThen env (byte p) p $ \r (k, v) -> more r k v
  where
    byte s = word8ToWord# (indexWord8OffAddr# s 0#)
    more q k v =
      case parseEntriesN env (n -# 1#) q of (# r, xs #) -> (# r, (k, v) : xs #)
    {-# INLINE more #-}

-- | 'parseEntriesN' near the end of the input.
parseEntriesTail :: Input -> Int# -> Addr# -> (# Addr#, [(Data, Data)] #)
parseEntriesTail _ 0# p = (# p, [] #)
parseEntriesTail env n p = withHead env p $ \h -> parseEntryThen env h p $ \q x ->
  case parseEntriesTail env (n -# 1#) q of (# r, xs #) -> (# r, x : xs #)

-- | Parse the entries of a map up to and including the end marker.
parseEntriesIndef :: Input -> Addr# -> (# Addr#, [(Data, Data)] #)
parseEntriesIndef env p = withHead env p $ \case
  0xff## -> (# plusAddr# p 1#, [] #)
  h -> parseEntryThen env h p $ \q x ->
    case parseEntriesIndef env q of (# r, xs #) -> (# r, x : xs #)

-- | Parse an entry of a map given the initial byte of the key.
parseEntryThen
  :: Input -> Word# -> Addr# -> (Addr# -> (Data, Data) -> (# Addr#, r #)) -> (# Addr#, r #)
parseEntryThen env h p ok = parseDataThen env h p $ \q k ->
  withHead env q $ \h' -> parseDataThen env h' q $ \r v -> ok r (k, v)
{-# INLINE parseEntryThen #-}

{-| Parse the arguments of the constructor with the given index, which must be at most 6, given the
initial byte of the list. -}
parseConstr :: Input -> Word# -> Word# -> Addr# -> (# Addr#, Data #)
parseConstr env i h p = case h of
  0x80## -> let !d = emptyConstr (W# i) in (# plusAddr# p 1#, d #)
  _ -> case parseList env p of (# q, xs #) -> (# q, Constr index xs #)
  where
    -- Nearly all constructors are 0 or 1, and testing for those is cheaper than a jump table.
    !index
      | isTrue# (ltWord# i 2##) = case i of 0## -> 0; _ -> 1
      | otherwise = case i of
          2## -> 2
          3## -> 3
          4## -> 4
          5## -> 5
          _ -> 6
{-# INLINE parseConstr #-}

{-| Parse what follows the tag 102: a list of exactly two elements, namely the index of the
constructor and the arguments. See Note [CBOR alternative tags] in "PlutusCore.Data". -}
parseConstrExtended :: Input -> Addr# -> (# Addr#, Data #)
parseConstrExtended env@(Input end _) p = case peekHead env p of
  0x82## -> body (plusAddr# p 1#)
  0x9f## -> case body (plusAddr# p 1#) of
    (# q, d #)
      | hasFailed q -> (# nullAddr#, noResult #)
      | otherwise -> case peekHead env q of
          0xff## -> (# plusAddr# q 1#, d #)
          _ -> (# nullAddr#, noResult #)
  h
    | isTrue# (gtWord# (minusWord# h 0x80##) 0x1b##) -> (# nullAddr#, noResult #)
    | otherwise -> case parseArgument env h p of
        (# q, 2## #) -> body q
        _ -> (# nullAddr#, noResult #)
  where
    body q = case peekHead env q of
      h
        | isTrue# (gtWord# h 0x1b##) -> (# nullAddr#, noResult #)
        | otherwise -> case parseArgument env h q of
            (# r, i #)
              | hasFailed r || isTrue# (geAddr# r end) -> (# nullAddr#, noResult #)
              -- As in the ordinary decoder, the conversion of a large
              -- alternative to Integer is needed only if its index is read.
              | otherwise -> case parseList env r of
                  (# s, xs #)
                    | isTooLong i -> (# s, Constr (toInteger (W# i)) xs #)
                    | otherwise -> (# s, Constr (IS (word2Int# i)) xs #)

-- | Small integers, selected by their shortest initial byte.
tinyInteger :: Word# -> Data
tinyInteger = smallAs id
{-# INLINE tinyInteger #-}

-- | The constructors that have a short tag, without arguments.
emptyConstr :: Word -> Data
emptyConstr = \case
  0 -> Constr 0 []
  1 -> Constr 1 []
  2 -> Constr 2 []
  3 -> Constr 3 []
  4 -> Constr 4 []
  5 -> Constr 5 []
  _ -> Constr 6 []
{-# INLINE emptyConstr #-}

{-| The result of the function for the integer that is encoded as the given byte. GHC makes each of
the results a top-level constant, so they are shared. -}
smallAs :: (Data -> Data) -> Word# -> Data
smallAs f = \case
  0## -> f (I 0)
  1## -> f (I 1)
  2## -> f (I 2)
  3## -> f (I 3)
  4## -> f (I 4)
  5## -> f (I 5)
  6## -> f (I 6)
  7## -> f (I 7)
  8## -> f (I 8)
  9## -> f (I 9)
  10## -> f (I 10)
  11## -> f (I 11)
  12## -> f (I 12)
  13## -> f (I 13)
  14## -> f (I 14)
  15## -> f (I 15)
  16## -> f (I 16)
  17## -> f (I 17)
  18## -> f (I 18)
  19## -> f (I 19)
  20## -> f (I 20)
  21## -> f (I 21)
  22## -> f (I 22)
  23## -> f (I 23)
  32## -> f (I (-1))
  33## -> f (I (-2))
  34## -> f (I (-3))
  35## -> f (I (-4))
  36## -> f (I (-5))
  37## -> f (I (-6))
  38## -> f (I (-7))
  39## -> f (I (-8))
  40## -> f (I (-9))
  41## -> f (I (-10))
  42## -> f (I (-11))
  43## -> f (I (-12))
  44## -> f (I (-13))
  45## -> f (I (-14))
  46## -> f (I (-15))
  47## -> f (I (-16))
  48## -> f (I (-17))
  49## -> f (I (-18))
  50## -> f (I (-19))
  51## -> f (I (-20))
  52## -> f (I (-21))
  53## -> f (I (-22))
  54## -> f (I (-23))
  _ -> f (I (-24))
{-# INLINE smallAs #-}

-- | A list of the integer that is encoded as the given byte.
smallList :: Word# -> Data
smallList = smallAs (\i -> List [i])
{-# NOINLINE smallList #-}

-- | One of 'smallObjects'.
shared :: Int# -> Data
shared i = case smallObjects of SmallArray small -> case indexSmallArray# small i of (# d #) -> d
{-# INLINE shared #-}

{-| Those objects of Note [Sharing small Data] that take two bytes, at these indices:

* 256 + i: the integer i, from -256 to 255
* 512 + b: the bytestring of the single byte b -}
smallObjects :: SmallArray Data
smallObjects = createSmallArray 768 (I 0) $ \objects -> do
  for_ [-256 .. 255] $ \i -> do
    let !n = toInteger i
    writeSmallArray objects (256 + i) $! I n
  for_ [0 .. 255] $ \b ->
    writeSmallArray objects (512 + b) $! B (BSU.unsafeTake 1 (BSU.unsafeDrop b allBytes))
  where
    !allBytes = BSI.unsafeCreate 256 $ \p ->
      for_ [0 .. 255] $ \b -> pokeByteOff p b (fromIntegral b :: Word8)
{-# NOINLINE smallObjects #-}
#endif
