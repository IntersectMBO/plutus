{-# LANGUAGE NoStrict #-}

{-| Lazy, off-chain only versions of some functions from "PlutusTx.Data.AssocMap".

These cannot be used in Plinth code. They are only safe if evaluating the input can never
throw an exception. See Note [Lazy off-chain conversions]. -}
module PlutusTx.Data.AssocMap.Lazy
  ( unsafeFromSOPList
  ) where

import PlutusTx.Builtins.Internal (BuiltinList (..), BuiltinPair (..))
import PlutusTx.Data.AssocMap (Map, unsafeFromBuiltinList)
import PlutusTx.IsData.Class (ToData (..))
import Prelude

{-| Like 'PlutusTx.Data.AssocMap.unsafeFromSOPList', but the keys and values are only encoded
when needed. It is unsafe in the same way: it doesn't check for duplicate keys.

Warning: evaluating the input, including its keys and values, must never throw an exception.
See Note [Lazy off-chain conversions]. -}
unsafeFromSOPList :: (ToData k, ToData a) => [(k, a)] -> Map k a
unsafeFromSOPList kvs =
  unsafeFromBuiltinList
    (BuiltinList [BuiltinPair (toBuiltinData k, toBuiltinData a) | (k, a) <- kvs])
{-# OPAQUE unsafeFromSOPList #-}
