{-# LANGUAGE NoStrict #-}

{-| Lazy, off-chain only versions of some functions from "PlutusTx.Data.List".

These cannot be used in Plinth code. They are only safe if evaluating the input can never
throw an exception. See Note [Lazy off-chain conversions]. -}
module PlutusTx.Data.List.Lazy
  ( fromSOP
  , concat
  ) where

import PlutusTx.Builtins.Internal (BuiltinList (..))
import PlutusTx.Data.List (List, fromBuiltinList, toBuiltinList)
import PlutusTx.IsData.Class (ToData (..))
import Prelude hiding (concat)

{- Note [Lazy off-chain conversions]
This package is compiled with 'Strict', so that evaluating Plinth code off-chain is as close as
possible to evaluating it on-chain. As a consequence, the regular functions for building 'List's
and 'Map's encode all the elements as soon as the result is evaluated.

This is wasteful for off-chain code which builds a large value that is only partially used. The
main example is the ledger translating a transaction to a 'ScriptContext': most scripts only read
a small part of it. The functions in the @Lazy@ modules encode an element only when it's needed.
They return the same types as the regular functions, and once evaluated, the same values. Records
defined using @asData@ evaluate their fields to WHNF only, so they can contain lazy 'List's and
'Map's. The fields that aren't 'List's or 'Map's are still encoded eagerly.

There are a few things to be aware of when using these functions:

- They can't be used in Plinth code: the plugin rejects them, because they construct a 'BuiltinList'
  directly. They are 'OPAQUE' so that GHC doesn't inline them into Plinth code, which would make
  the error harder to understand.

- They must only be used if evaluating the elements can never throw an exception. The functions
  themselves never run as part of a script, but the 'Data' they return can be passed to a script as
  an argument, and then an element is evaluated when the script first reads it, inside the CEK
  machine. If that throws, one of the following happens, whereas with the regular functions the
  exception would be thrown before running the script:

    - If the script doesn't read the element, nobody notices.
    - If it does, and the exception is one of those caught by the CEK machine (see its
      'MonadError' instance), evaluation returns a 'PanicMachineError', which is easy to mistake
      for the script failing.
    - Otherwise the exception escapes from the evaluator.

- An element that hasn't been evaluated retains everything it was built from, e.g. the whole
  transaction. Use 'Control.DeepSeq.rnf' to evaluate the result fully.
-}

{-| Like 'PlutusTx.Data.List.fromSOP', but the elements are only encoded when needed.

Warning: evaluating the input, including its elements, must never throw an exception.
See Note [Lazy off-chain conversions]. -}
fromSOP :: ToData a => [a] -> List a
fromSOP xs = fromBuiltinList (BuiltinList (map toBuiltinData xs))
{-# OPAQUE fromSOP #-}

{-| Concatenate a regular list of data-backed lists, without evaluating the elements.

Warning: evaluating the input, including its elements, must never throw an exception.
See Note [Lazy off-chain conversions]. -}
concat :: [List a] -> List a
concat ls = fromBuiltinList (BuiltinList (concatMap elements ls))
  where
    elements l = case toBuiltinList l of BuiltinList ds -> ds
{-# OPAQUE concat #-}
