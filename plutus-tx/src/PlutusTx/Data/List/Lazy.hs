{-# LANGUAGE NoStrict #-}

{-| Lazy versions of functions from "PlutusTx.Data.List", for off-chain code only.
See Note [Lazy off-chain conversions]. -}
module PlutusTx.Data.List.Lazy
  ( fromSOP
  , concat
  ) where

import PlutusTx.Builtins.Internal (BuiltinList (..))
import PlutusTx.Data.List (List, fromBuiltinList, toBuiltinList)
import PlutusTx.IsData.Class (ToData (..))
import Prelude hiding (concat)

{- Note [Lazy off-chain conversions]
This package is compiled with 'Strict' to keep off-chain evaluation close to on-chain evaluation,
so the regular functions encode every element of a 'List' or 'Map' upfront. That is wasteful for
off-chain code like the ledger, which builds script contexts that scripts may only partly read.
The functions in the @Lazy@ modules return the same values, but only encode an element when needed.

- Evaluating the elements must never throw. A script reads its arguments inside the CEK machine, so
  an exception would either go unnoticed, if the element isn't read, or surface during script
  evaluation, usually as a 'PanicMachineError' that looks like a script failure.
- Unevaluated elements retain what they were built from. Use 'Control.DeepSeq.rnf' to force them.
- The plugin rejects these functions, since they construct a 'BuiltinList' directly.
-}

{-| Like 'PlutusTx.Data.List.fromSOP', but only encodes the elements when needed.
Warning: evaluating the elements must never throw. -}
fromSOP :: ToData a => [a] -> List a
fromSOP xs = fromBuiltinList (BuiltinList (map toBuiltinData xs))
{-# OPAQUE fromSOP #-}

{-| Concatenate data-backed lists without evaluating the elements.
Warning: evaluating the elements must never throw. -}
concat :: [List a] -> List a
concat ls = fromBuiltinList (BuiltinList (concatMap elements ls))
  where
    elements l = case toBuiltinList l of BuiltinList ds -> ds
{-# OPAQUE concat #-}
