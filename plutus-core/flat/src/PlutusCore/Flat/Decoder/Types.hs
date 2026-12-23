{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE CPP #-}
{-# LANGUAGE DeriveFunctor #-}

-- | Strict Decoder Types
module PlutusCore.Flat.Decoder.Types
  ( Get (..)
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
import Data.Word (Word8)
import Foreign (Ptr)

#if MIN_VERSION_base(4,9,0)
import Control.Monad.Fail qualified as Fail
#endif

{-|
A decoder.

Given:

* end of input buffer

* current position in input buffer

Returns:

* decoded value

* new position in input buffer -}
newtype Get a
  = Get
  { runGet
      :: Ptr Word8
      -> S
      -> IO (GetResult a)
  }

-- Seems to give better performance than the derived version
instance Functor Get where
  fmap f g =
    Get $ \end s -> do
      GetResult s' a <- runGet g end s
      return $ GetResult s' (f a)
  {-# INLINE fmap #-}

-- Is this correct?
instance NFData (Get a) where
  rnf !_ = ()

instance Show (Get a) where
  show _ = "Get"

instance Applicative Get where
  pure x = Get (\_ ptr -> return $ GetResult ptr x)
  {-# INLINE pure #-}
  Get f <*> Get g =
    Get $ \end ptr1 -> do
      GetResult ptr2 f' <- f end ptr1
      GetResult ptr3 g' <- g end ptr2
      return $ GetResult ptr3 (f' g')
  {-# INLINE (<*>) #-}
  Get f *> Get g =
    Get $ \end ptr1 -> do
      GetResult ptr2 _ <- f end ptr1
      g end ptr2
  {-# INLINE (*>) #-}

instance Monad Get where
  return = pure
  {-# INLINE return #-}
  (>>) = (*>)
  {-# INLINE (>>) #-}
  Get x >>= f =
    Get $ \end s -> do
      GetResult s' x' <- x end s
      runGet (f x') end s'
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

{- Note [Unboxing the cursor in decoder exceptions]
Why take @S p b@ apart just to put it back together? It changes when we allocate
the 'S'. We used to allocate one every time we read a variable index. Now we
only need one if the read fails.

Suppose the UPLC decoder is about to call @dWord64@ to read a variable index.
It knows which byte to read (@p@) and how many bits of that byte it has already
read (@b@). At this point @p@ and @b@ are two separate values.

We used to write

    notEnoughSpace end s = throwIO $ NotEnoughSpace (end, s)

The exception uses the whole cursor @s@. GHC 9.6.7 therefore made the caller
allocate it before @dWord64@ even checked whether there was enough input.
Here's what the generated code did, in pseudocode.

    allocate s = S p b
    call dWord64(end, s)
        get p and b from s
        if there aren't enough bits left
            throw NotEnoughSpace (end, s)
        read the index using p and b

Now we write

    notEnoughSpace end (S p b) = throwIO $ NotEnoughSpace (end, S p b)

This tells GHC how to build the cursor from @p@ and @b@ if the check fails.
GHC can now pass those two values straight to @dWord64@.

    call dWord64(end, p, b)
        if there aren't enough bits left
            allocate s = S p b
            throw NotEnoughSpace (end, s)
        read the index using p and b

We also tried @!s@. That forces evaluation of @s@, but the exception still uses
the whole @s@, so GHC still generated the first version.

Why leave @end@ alone? The decoder already has a 'Ptr' to the end of the input.
It passes that same 'Ptr' to every call, so there's no allocation per read to save.
-}

-- See Note [Unboxing the cursor in decoder exceptions].
notEnoughSpace :: Ptr Word8 -> S -> IO a
notEnoughSpace end (S p b) = throwIO $ NotEnoughSpace (end, S p b)

-- See Note [Unboxing the cursor in decoder exceptions].
tooMuchSpace :: Ptr Word8 -> S -> IO a
tooMuchSpace end (S p b) = throwIO $ TooMuchSpace (end, S p b)

-- See Note [Unboxing the cursor in decoder exceptions].
badEncoding :: Ptr Word8 -> S -> String -> IO a
badEncoding end (S p b) msg = throwIO $ BadEncoding (end, S p b) msg

badOp :: String -> IO a
badOp msg = throwIO $ BadOp msg

instance Exception DecodeException
