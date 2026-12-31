{-# LANGUAGE NoStrict #-}

{-| Lazy versions of functions from "PlutusTx.Data.AssocMap", for off-chain code only.
See Note [Lazy off-chain conversions]. -}
module PlutusTx.Data.AssocMap.Lazy
  ( unsafeFromSOPList
  ) where

import PlutusTx.Builtins.Internal (BuiltinList (..), BuiltinPair (..))
import PlutusTx.Data.AssocMap (Map, unsafeFromBuiltinList)
import PlutusTx.IsData.Class (ToData (..))

{-| Like 'PlutusTx.Data.AssocMap.unsafeFromSOPList', but only encodes the keys and values when
needed. Warning: evaluating them must never throw. -}
unsafeFromSOPList :: (ToData k, ToData a) => [(k, a)] -> Map k a
unsafeFromSOPList kvs =
  unsafeFromBuiltinList
    (BuiltinList [BuiltinPair (toBuiltinData k, toBuiltinData a) | (k, a) <- kvs])
{-# OPAQUE unsafeFromSOPList #-}
