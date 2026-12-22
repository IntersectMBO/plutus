{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE CPP #-}
{-# LANGUAGE DeriveFunctor #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE UnboxedTuples #-}
{-# LANGUAGE ViewPatterns #-}

-- | Strict Decoder Types
module PlutusCore.Flat.Decoder.Types
  ( Get (Get, runGet)
  , S (..)
  , GetResult (..)
  , Decoded
  , DecodeException (..)
  , notEnoughSpace
  , tooMuchSpace
  , badEncoding
  , badOp
  ) where

import Control.DeepSeq (NFData (..))
import Control.Exception (Exception, throwIO)
import Data.Kind (Type)
import Data.Word (Word8)
import GHC.Exts (Addr#, Int (I#), Int#, RealWorld, State#, TYPE)
import GHC.IO (IO (..))
import GHC.Ptr (Ptr (..))

#if MIN_VERSION_base(4,9,0)
import Control.Monad.Fail qualified as Fail
#endif

-- See Note [Unboxed decoder results].
type S# (a :: TYPE rep) = (# State# RealWorld, Addr#, Int#, a #)

-- | A decoder that reads a value and returns the updated input cursor.
newtype Get (a :: Type) = GetRep (S# Addr# -> S# a)

{- Note [Unboxed decoder results]
Why a specialized term decoder still allocated

Consider the UPLC decoder in "UntypedPlutusCore.Core.Instance.Flat".

    go = handleTerm =<< decodeTermTag
    handleTerm 3 = Apply <$> decode <*> go <*> go

"PlutusCore.Default.Flat" inlines 'decodeTermInline' into the on-chain 'decodeTerm'
method. GHC knows that the annotation is @()@ and eliminates the annotation read.
The two recursive calls to @go@ remain. With the old representation

    newtype Get a = Get (Ptr Word8 -> S -> IO (GetResult a))

each child returned a heap object containing its final byte address, bit offset and term.
The parent immediately unpacked it. In particular, the second child starts at the cursor
returned by the first. UNPACK on the cursor fields saved boxes inside 'GetResult' but
GHC 9.6.7 still allocated the outer 'GetResult' for each child.

A local worker around @handleTerm =<< decodeTermTag@ returning @IO (S, Term ...)@ also
worked. GHC split the pair and cursor into separate return values, but the result depended
on a NOINLINE pragma on the worker. Another prototype, @fixGet@, tied the recursive knot
with a worker returning an unboxed tuple. It captured the initial buffer end and assumed
every recursive call used the same bounds.
Both approaches required special treatment of the term loop. Putting the calling convention
in 'Get' gives every decoder the same unboxed return, including calls through an unknown
element decoder, and each invocation still supplies its own buffer end.

What crosses a call

    (# rw,  addr,  bit,  end #)  -- input
    (# rw', addr', bit', x   #)  -- output

The first three fields of 'S#' carry the IO state token and the cursor. The last field
has kind @TYPE rep@ so it can hold an 'Addr#' on entry and a lifted value on return.
The token orders the reads and takes no space at runtime. The tuple groups the arguments
in Haskell. GHC passes the fields separately. The decoded value itself can still be boxed.
When sequencing two decoders, the second gets the first one's output token and cursor
along with the original end address. Keeping the token in the tuple lets both directions
use the same type. This also allocated slightly less than passing the token separately
in @validation-decode@ (27.75 versus 28.36 MB per pass).

An unlifted input record alone left the recursive result allocation unchanged. Encoding
the cursor as a single bit offset added arithmetic to recover the address and bit index.
Keeping those fields separate also matches how the primitive readers access the input.

Why the pattern is on 'Get'

@IO :: Type -> Type@ requires a lifted result. Replacing 'GetResult' with an unboxed
tuple would make @IO (GetResult a)@ ill-kinded, even with a pattern synonym. An ordinary
pair would still rely on GHC eliminating its allocation. 'GetRep' takes the IO token
directly so it can return all four fields in one unboxed tuple.

The bidirectional 'Get' pattern lets primitive readers keep writing ordinary IO actions
with 'peek' and 'throwIO'. Its builder unpacks the result of the action. In the other
direction 'runDecoder' reconstructs the old IO action for pattern matches and 'runGet'.
Bundling both names with the type preserves @Get (..)@ imports. Clients that used 'coerce'
to reach the old representation need to use the builder or selector instead.

The adapters inline so GHC can cancel the conversions around a visible reader. Rewriting
primitive readers to use 'GetRep' directly gave the same allocation and little change in
CPU time. The 'Functor', 'Applicative' and 'Monad' instances use 'GetRep' directly because
they also have to work when the decoder being called is opaque to GHC.

When values are forced

Matching on 'GetResult' used to force its strict value field, even in @m *> n@ where
the value is discarded. An unboxed tuple can contain a lazy lifted field. The bangs in
the instances restore the original demand on intermediate values. The final value can
remain lazy until the caller inspects the result. For example, discarding the IO result
of @runGet (pure undefined) end s@ succeeds, while @pure undefined *> pure ()@ must fail.

A custom action supplied to the 'Get' builder is different. Extracting the cursor when
the action runs forces its 'GetResult' and hence its strict fields, even if the caller
subsequently discards the result of 'runGet'.

Why 'decodeListWith' evaluates the decoder and inlines two steps

For a UPLC list constant, 'decodeDefaultUniValue' chooses the element decoder from a
type read off the wire. That decoder can be a thunk. Even after the first application,
the loop kept a reference to the thunk. On GHC 9.6.7 this sent the unboxed arguments
through the runtime's generic application code, building partial applications for each
element. A separate @decoder `seq` ...@ still produced the slow calls. Binding the
function returned by 'evaluate' and using that binding throughout the loop avoided them.
The first list marker is read before 'evaluate' so an empty list never demands the decoder.

There was a second cost even for a statically known list of 'Bool'. Checking that each
decoded value is evaluated is appreciable work compared with reading one bit. Inlining
two steps per recursive call reduces loop overhead while preserving that check. Each
step reads its own marker, so the list can end after either step. The existing path for
a decoder that consumed no bits still reuses the first value. Specializing the 'Flat'
instance for @[Bool]@ would miss the runtime choice of decoder in UPLC.

How we checked this

We timed both paths on GHC 9.6.7 with 4,096 alternating Booleans. The first benchmark
decodes the list through a polymorphic 'Flat' instance. The second decodes a UPLC program
whose only term is that list as a constant. Both force the result. Median CPU times in
microseconds on one performance core of an i7-13700H were

    Decoder                          Flat list    UPLC program
    Original                               76             104
    Unboxed Get                            80             182
    Unboxed Get, evaluate and two steps    70              76

In a separate comparison, 'evaluate' alone cut the UPLC time from 181 to 93 microseconds
and left the standalone list time unchanged. The absolute timings vary with the CPU, list
length and bit pattern. The standalone benchmark alone would have missed the cost of
applying a decoder chosen at runtime.

Across 89 scripts in @validation-decode@, allocation fell from 56.31 MB to 27.75 MB per
pass. The local pair worker reached 33.26 MB. In the final STG for the on-chain 'Apply'
case, both children return the cursor fields and term directly.
-}

{-| Constructs or inspects a decoder in terms of the end pointer and current cursor.
The supplied action must produce a 'GetResult' even if the caller discards it, since
the decoder extracts the new cursor when the action runs. -}
pattern Get :: (Ptr Word8 -> S -> IO (GetResult a)) -> Get a
pattern Get {runGet} <- (runDecoder -> runGet)
  where
    Get f = GetRep $ \(# rw, addr, bit, end #) ->
      case f (Ptr end) (S (Ptr addr) (I# bit)) of
        IO run -> case run rw of
          (# rw', GetResult (S (Ptr addr') (I# bit')) x #) -> (# rw', addr', bit', x #)

{-# COMPLETE Get #-}
{-# INLINE Get #-}

runDecoder :: Get a -> Ptr Word8 -> S -> IO (GetResult a)
runDecoder (GetRep g) (Ptr end) (S (Ptr addr) (I# bit)) = IO $ \rw ->
  case g (# rw, addr, bit, end #) of
    (# rw', addr', bit', x #) -> (# rw', GetResult (S (Ptr addr') (I# bit')) x #)
{-# INLINE runDecoder #-}

instance Functor Get where
  fmap f (GetRep g) = GetRep $ \input ->
    case g input of
      (# rw', addr, bit, !x #) -> (# rw', addr, bit, f x #)
  {-# INLINE fmap #-}

-- Is this correct?
instance NFData (Get a) where
  rnf !_ = ()

instance Show (Get a) where
  show _ = "Get"

instance Applicative Get where
  pure x = GetRep $ \(# rw, addr, bit, _ #) -> (# rw, addr, bit, x #)
  {-# INLINE pure #-}
  GetRep f <*> GetRep g = GetRep $ \input@(# _, _, _, end #) ->
    case f input of
      (# rw', addr, bit, !h #) -> case g (# rw', addr, bit, end #) of
        (# rw'', addr', bit', !x #) -> (# rw'', addr', bit', h x #)
  {-# INLINE (<*>) #-}
  GetRep f *> GetRep g = GetRep $ \input@(# _, _, _, end #) ->
    case f input of
      (# rw', addr, bit, !_ #) -> g (# rw', addr, bit, end #)
  {-# INLINE (*>) #-}

instance Monad Get where
  return = pure
  {-# INLINE return #-}
  (>>) = (*>)
  {-# INLINE (>>) #-}
  GetRep g >>= f = GetRep $ \input@(# _, _, _, end #) ->
    case g input of
      (# rw', addr, bit, !x #) -> case f x of
        GetRep k -> k (# rw', addr, bit, end #)
  {-# INLINE (>>=) #-}
#if !(MIN_VERSION_base(4,13,0))
  fail = failGet
#endif

#if MIN_VERSION_base(4,9,0)
instance Fail.MonadFail Get where
  fail = failGet
#endif
{-# INLINE failGet #-}
failGet :: String -> Get a
failGet msg = Get $ \end s -> badEncoding end s msg

-- | Decoder state
data S
  = S
  { currPtr :: {-# UNPACK #-} !(Ptr Word8)
  , usedBits :: {-# UNPACK #-} !Int
  }
  deriving (Show, Eq, Ord)

data GetResult a
  = GetResult {-# UNPACK #-} !S !a
  deriving (Functor)

-- | A decoded value
type Decoded a = Either DecodeException a

-- | An exception during decoding
data DecodeException
  = NotEnoughSpace Env
  | TooMuchSpace Env
  | BadEncoding Env String
  | BadOp String
  deriving (Show, Eq, Ord)

type Env = (Ptr Word8, S)

notEnoughSpace :: Ptr Word8 -> S -> IO a
notEnoughSpace endPtr s = throwIO $ NotEnoughSpace (endPtr, s)

tooMuchSpace :: Ptr Word8 -> S -> IO a
tooMuchSpace endPtr s = throwIO $ TooMuchSpace (endPtr, s)

badEncoding :: Ptr Word8 -> S -> String -> IO a
badEncoding endPtr s msg = throwIO $ BadEncoding (endPtr, s) msg

badOp :: String -> IO a
badOp msg = throwIO $ BadOp msg

instance Exception DecodeException
