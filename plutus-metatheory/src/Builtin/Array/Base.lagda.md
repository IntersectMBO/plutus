---
title: Builtin.Array.Base
layout: page
---

```
module Builtin.Array.Base where

open import Data.List
open import Data.Nat using (ℕ; _<?_; _≤?_)
open import Data.Integer using (ℤ; -[1+_]; +_)
open import Data.Maybe using (Maybe; nothing; just)
open import Data.Fin using (fromℕ<; zero; suc)
open import Relation.Nullary using (yes; no)
```

## Semantics of arrays

The denotation of the array type is identical to that of lists, but we expect
that in practice arrays will be implemented in such a way that the
`lengthOfArray` and `indexArray` functions will be constant time and listToArray
may be nontrivial, requiring linear time.

```
Array : Set → Set
Array = List

private variable
  A : Set
```

## Built-in functions on Array

### Batch 6

```
lengthOfArray : Array A → ℤ
lengthOfArray xs = + (length xs)

listToArray : List A → Array A
listToArray xs = xs

indexArray : Array A → ℤ → Maybe A
indexArray xs (-[1+ n ]) = nothing
indexArray xs (+ n)
  with n <? length xs
... | yes n<len = just (lookup xs (fromℕ< n<len))
... | no _ = nothing
```

### Batch 7

`multiIndexArray xs is` looks up all the indices `is` in `xs`. Indices are zero-based, and
the elements are returned in the order of the indices. An index can occur more than once.
The builtin fails if one of the indices is out of bounds, or if there are more than 1024
indices.

```
maximumIndexCount : ℕ
maximumIndexCount = 1024

indexAll : Array A → List ℤ → Maybe (List A)
indexAll _  [] = just []
indexAll xs (i ∷ is)
  with indexArray xs i
... | nothing = nothing
... | just y
  with indexAll xs is
... | nothing = nothing
... | just ys = just (y ∷ ys)

multiIndexArray : Array A → List ℤ → Maybe (List A)
multiIndexArray xs is
  with length is ≤? maximumIndexCount
... | yes _ = indexAll xs is
... | no _  = nothing
```

## Haskell bindings

These names are used by the test suite `test-array`, which compares the compiled functions
with the Haskell implementations of the same builtins.

```
{-# COMPILE GHC lengthOfArray as agdaLengthOfArray #-}
{-# COMPILE GHC listToArray as agdaListToArray #-}
{-# COMPILE GHC indexArray as agdaIndexArray #-}
{-# COMPILE GHC multiIndexArray as agdaMultiIndexArray #-}
```

