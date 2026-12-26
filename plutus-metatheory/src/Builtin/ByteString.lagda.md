---
title: Builtin.ByteString
layout: page
---

```
module Builtin.ByteString where
```

This module defines the semantics of the Cardano builtin functions on ByteStrings. It only
exports the builtins. They are defined in terms of the pure ByteString library in
`Builtin.ByteString.Base`; this module adds the handling of integer arguments, and the
bounds and failure conditions of each builtin.

## Imports

```
open import Builtin.ByteString.Base
  using (ByteString; []; _∷_; _≟_; _++_; length; take; drop; index; replicate;
         natToByteStringLE; natToByteStringBE; natToByteStringLenLE;
         natToByteStringLenBE; byteStringToNatLE; byteStringToNatBE;
         toBits; fromBits; setBits;
         bitAnd; bitOr; bitXor; complement; shift; rotate; countBits; findFirstBit)
open import Builtin.CByteString using (cBS; mkCByteString)
open import Builtin.Binary hiding (_≟_)
open import Data.Maybe using (Maybe; just; nothing; _>>=_)
open import Data.Integer using (ℤ; +_)
open import Data.Nat using (ℕ; suc; _*_; _∸_; _^_; _<ᵇ_)
open import Relation.Nullary.Decidable using (yes; no; does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Bool using (Bool; true; false; T; _∧_; if_then_else_)
open import Function.Base using (_∘_; _$_)
open import Utils using (List; []; _∷_; toList; mapM; MaybeMonad; intToFin)

import Data.Fin as Fin
import Data.Maybe as Maybe
import Data.Vec as Vec
import Data.Nat.Properties as ℕ
import Data.Integer as ℤ
import Builtin.Integer.Base as ℤ
import Builtin.ByteString.Order as Order
```

## Cardano Builtin Functions on ByteString

The builtins are grouped by the batch that introduced them. A builtin that can fail
returns a `Maybe`, where `nothing` signals an error; the others are total.

Most builtins fail if one of their ByteString arguments is longer than 65536 bytes. They
check this with `mkCByteString` from `Builtin.CByteString`. The exceptions, which are
pointed out below, are `lengthOfByteString`, `writeBits`, `shiftByteString` and
`rotateByteString`. The bound applies to arguments only, so a builtin can return a longer
ByteString.

Some builtins require an integer argument to fit in a signed 64-bit integer, that is, to
lie in `[-2⁶³, 2⁶³ - 1]`. `fitsInt64` checks this range.

```
private
  fitsInt64 : ℤ → Bool
  fitsInt64 (ℤ.pos n)    = n <ᵇ 2 ^ 63
  fitsInt64 (ℤ.negsuc n) = n <ᵇ 2 ^ 63
```

### Batch 1

`appendByteString` concatenates two ByteStrings: `[c₁, …, cₘ]` and `[d₁, …, dₙ]` give
`[c₁, …, cₘ, d₁, …, dₙ]`.

```
appendByteString : ByteString → ByteString → Maybe ByteString
appendByteString b₁ b₂ = do
  cBS bs₁ _ ← mkCByteString b₁
  cBS bs₂ _ ← mkCByteString b₂
  just (bs₁ ++ bs₂)
```

`consByteString c s` prepends the byte `c` to `s`. It requires `0 ≤ c ≤ 255`, and fails
otherwise. An earlier semantics variant of this builtin instead reduces `c` modulo 256 and
never fails; only the current variant is defined here.

```
consByteStringV2 : ℤ → ByteString → Maybe ByteString
consByteStringV2 (ℤ.negsuc _) _ = nothing
consByteStringV2 (ℤ.pos n)    b with n ℕ.<? 2 ^ 8
... | no _  = nothing
... | yes p = do
  cBS bs _ ← mkCByteString b
  just (natToByte n p ∷ bs)
```

`sliceByteString s k b` returns the substring of `b` of length `k` starting at the
zero-based position `s`. It does not fail when the arguments are out of range: negative
arguments are treated as zero, and the substring stops at the end of `b`. That is, for
`b = [c₀, …, cₙ₋₁]` the result is `[cᵢ, …, cⱼ₋₁]` where `i = min(max(s, 0), n)` and
`j = min(i + max(k, 0), n)`. For example, slicing `"TheCakeIsALie"` from position `-3`
with length `5` gives `"TheCa"`.

Both arguments must, however, fit in a signed 64-bit integer, that is, lie in
`[-2⁶³, 2⁶³ - 1]`; otherwise the builtin fails.

```
sliceByteString : ℤ → ℤ → ByteString → Maybe ByteString
sliceByteString start subStrLen b = do
  cBS bs _ ← mkCByteString b
  if fitsInt64 start ∧ fitsInt64 subStrLen
    then just (take (clamp subStrLen) (drop (clamp start) bs))
    else nothing
  where
    clamp : ℤ → ℕ
    clamp (ℤ.pos n)    = n
    clamp (ℤ.negsuc _) = 0
```

`lengthOfByteString` returns the number of bytes in a ByteString, which can have any
length. `indexByteString s i` returns the byte at the zero-based position `i` of `s`, as an
integer between 0 and 255, and fails unless `0 ≤ i < length s`. The comparisons use the
lexicographic order defined in `Builtin.ByteString.Order`.

```
lengthOfByteString : ByteString → ℤ
lengthOfByteString = (+_) ∘ length

indexByteString : ByteString → ℤ → Maybe ℤ
indexByteString _ (ℤ.negsuc _) = nothing
indexByteString b (ℤ.pos i)    = do
  cBS bs _ ← mkCByteString b
  c        ← index i bs
  just (+ byteToNat c)

equalsByteString : ByteString → ByteString → Maybe Bool
equalsByteString b₁ b₂ = do
  cBS bs₁ _ ← mkCByteString b₁
  cBS bs₂ _ ← mkCByteString b₂
  just (does (bs₁ ≟ bs₂))

lessThanByteString : ByteString → ByteString → Maybe Bool
lessThanByteString b₁ b₂ = do
  cBS bs₁ _ ← mkCByteString b₁
  cBS bs₂ _ ← mkCByteString b₂
  just (bs₁ Order.<ᵇ bs₂)

lessThanEqualsByteString : ByteString → ByteString → Maybe Bool
lessThanEqualsByteString b₁ b₂ = do
  cBS bs₁ _ ← mkCByteString b₁
  cBS bs₂ _ ← mkCByteString b₂
  just (bs₁ Order.≤ᵇ bs₂)
```

### Batch 4

Conversions between non-negative integers and ByteStrings. The first argument of each
builtin selects the byte order: big-endian if it is `true`, and little-endian if it is
`false`.

`integerToByteString e w n` converts the integer `n` to a ByteString of width `w`. It
requires `0 ≤ w ≤ 8192` and `0 ≤ n < 256⁸¹⁹² = 2⁶⁵⁵³⁶`, and fails otherwise; in particular
it fails on negative inputs.

* If `w = 0`, the result is as short as possible: the base-256 digits of `n`, without
  leading zero bytes. In particular `0` is converted to the empty ByteString.
* If `w > 0`, the result is exactly `w` bytes long, padded with `0x00` bytes on the right
  in little-endian order and on the left in big-endian order. The builtin fails if `n`
  does not fit in `w` bytes, that is, if `n ≥ 2⁸ʷ`. In particular `0` is converted to `w`
  zero bytes.

For example, the five-byte little-endian representation of `0x123456` is
`[0x56, 0x34, 0x12, 0x00, 0x00]`, and its five-byte big-endian representation is
`[0x00, 0x00, 0x12, 0x34, 0x56]`. When `w > 0`, the check `n < 2 ^ (8 * w)` also implies
the bound `n < 2 ^ 65536`.

```
integerToByteString : Bool → ℤ → ℤ → Maybe ByteString
integerToByteString _          (ℤ.pos 0) (ℤ.pos 0) = just []
integerToByteString endianness (ℤ.pos 0) (ℤ.pos n) with n ℕ.<? 2 ^ 65536
... | no _ = nothing
... | yes p = just $
  if endianness
    then natToByteStringBE n p
    else natToByteStringLE n p
integerToByteString endianness (ℤ.pos w) (ℤ.pos n)
  with w ℕ.≤? 8192 | n ℕ.<? 2 ^ (8 * w)
... | yes _ | yes p = just $
  if endianness
    then natToByteStringLenBE w n p
    else natToByteStringLenLE w n p
... | _     | _     = nothing
integerToByteString _ _ _   = nothing
```

`byteStringToInteger e s` converts a ByteString to a non-negative integer. For
`s = [c₀, …, cₙ₋₁]` the result is `c₀ + 256c₁ + ⋯ + 256ⁿ⁻¹cₙ₋₁` in little-endian
order, and `256ⁿ⁻¹c₀ + ⋯ + 256cₙ₋₂ + cₙ₋₁` in big-endian order. The empty ByteString is
converted to `0`.

```
byteStringToInteger : Bool → ByteString → Maybe ℤ
byteStringToInteger endianness b = do
  cBS bs _ ← mkCByteString b
  just (+ (if endianness then byteStringToNatBE bs else byteStringToNatLE bs))
```

### Batch 5

Logical and bitwise operations on ByteStrings. Most of them work on the bit-level view of
a ByteString defined in `Builtin.ByteString.Base`, in which a ByteString of `n` bytes is
the bitstring `b₈ₙ₋₁ ⋯ b₀`, and bit `0` is the least significant bit of the last byte.

`andByteString`, `orByteString` and `xorByteString` extend the bitwise operations ∧, ∨ and
⊕ to ByteStrings. When the inputs have different lengths, the first argument decides what
happens. If it is `false`, the longer input is truncated on the right to the length of the
shorter one. If it is `true`, the shorter input is extended on the right to the length of
the longer one, with 𝟷 bits for `andByteString` and 𝟶 bits for `orByteString` and
`xorByteString`, so that the extra bytes of the longer input are copied unchanged.
`complementByteString` flips every bit.

```
andByteString : Bool → ByteString → ByteString → Maybe ByteString
andByteString extend b₁ b₂ = do
  cBS bs₁ _ ← mkCByteString b₁
  cBS bs₂ _ ← mkCByteString b₂
  just (bitAnd extend bs₁ bs₂)

orByteString : Bool → ByteString → ByteString → Maybe ByteString
orByteString extend b₁ b₂ = do
  cBS bs₁ _ ← mkCByteString b₁
  cBS bs₂ _ ← mkCByteString b₂
  just (bitOr extend bs₁ bs₂)

xorByteString : Bool → ByteString → ByteString → Maybe ByteString
xorByteString extend b₁ b₂ = do
  cBS bs₁ _ ← mkCByteString b₁
  cBS bs₂ _ ← mkCByteString b₂
  just (bitXor extend bs₁ bs₂)

complementByteString : ByteString → Maybe ByteString
complementByteString b = do
  cBS bs _ ← mkCByteString b
  just (complement bs)
```

`shiftByteString s k` and `rotateByteString s k` move the bits of `s` by `k` places, towards
the most significant end if `k` is positive and towards the least significant end if it is
negative. They accept a ByteString of any length, but fail if `k` does not fit in a signed
64-bit integer.

```
shiftByteString : ByteString → ℤ → Maybe ByteString
shiftByteString bs k = if fitsInt64 k then just (shift bs k) else nothing

rotateByteString : ByteString → ℤ → Maybe ByteString
rotateByteString bs k = if fitsInt64 k then just (rotate bs k) else nothing
```

`countSetBits` returns the number of bits that are 𝟷, and `findFirstSetBit` the index of the
lowest one, or `-1` if there is none.

```
countSetBits : ByteString → Maybe ℤ
countSetBits b = do
  cBS bs _ ← mkCByteString b
  just (countBits bs)

findFirstSetBit : ByteString → Maybe ℤ
findFirstSetBit b = do
  cBS bs _ ← mkCByteString b
  just (findFirstBit bs)
```

`readBit s i` returns the bit `bᵢ` of `s`, and fails unless `0 ≤ i < 8 * length s`.
`writeBits s J u` sets every bit of `s` whose index occurs in the list `J` to `u` (𝟷 for
`true`, 𝟶 for `false`), and leaves the other bits unchanged. `J` may contain repetitions,
and the builtin fails if any index in `J` is out of bounds. It also fails if `s` is longer
than 4096 bytes. Integer indices are converted with `intToFin`, which fails on out-of-range
values.

```
readBit : ByteString → ℤ → Maybe Bool
readBit b j = do
  cBS bs _ ← mkCByteString b
  Maybe.map (Vec.lookup (toBits bs)) (intToFin j)

writeBits : ByteString → List ℤ → Bool → Maybe ByteString
writeBits bs js u with length bs ℕ.≤? 4096
... | no _  = nothing
... | yes _ =
  Maybe.map (λ is → fromBits (length bs) (setBits (toList is) u (toBits bs)))
            (mapM intToFin js)
```

`replicateByte l B` returns the ByteString of length `l` whose bytes are all `B`. It fails
unless `0 ≤ l ≤ 8192` and `0 ≤ B ≤ 255`.

```
replicateByte : ℤ → ℤ → Maybe ByteString
replicateByte (ℤ.pos l) (ℤ.pos b) with l ℕ.≤? 8192 | b ℕ.<? 2 ^ 8
... | yes _ | yes p = just (replicate l (natToByte b p))
... | _     | _     = nothing
replicateByte _ _ = nothing
```

## Exported Names

These give the compiled functions stable names, so that they can be tested against their
Haskell counterparts.

```
{-# COMPILE GHC appendByteString as agdaAppendByteString #-}
{-# COMPILE GHC consByteStringV2 as agdaConsByteStringV2 #-}
{-# COMPILE GHC sliceByteString as agdaSliceByteString #-}
{-# COMPILE GHC lengthOfByteString as agdaLengthOfByteString #-}
{-# COMPILE GHC indexByteString as agdaIndexByteString #-}
{-# COMPILE GHC equalsByteString as agdaEqualsByteString #-}
{-# COMPILE GHC lessThanByteString as agdaLessThanByteString #-}
{-# COMPILE GHC lessThanEqualsByteString as agdaLessThanEqualsByteString #-}
{-# COMPILE GHC integerToByteString as agdaIntegerToByteString #-}
{-# COMPILE GHC byteStringToInteger as agdaByteStringToInteger #-}
{-# COMPILE GHC andByteString as agdaAndByteString #-}
{-# COMPILE GHC orByteString as agdaOrByteString #-}
{-# COMPILE GHC xorByteString as agdaXorByteString #-}
{-# COMPILE GHC complementByteString as agdaComplementByteString #-}
{-# COMPILE GHC shiftByteString as agdaShiftByteString #-}
{-# COMPILE GHC rotateByteString as agdaRotateByteString #-}
{-# COMPILE GHC countSetBits as agdaCountSetBits #-}
{-# COMPILE GHC findFirstSetBit as agdaFindFirstSetBit #-}
{-# COMPILE GHC readBit as agdaReadBit #-}
{-# COMPILE GHC writeBits as agdaWriteBits #-}
{-# COMPILE GHC replicateByte as agdaReplicateByte #-}
```

Some tests, including the examples from CIP-122 and CIP-123:

```
private
  -- A byte literal; the bound is checked by computation.
  w : (n : ℕ) → {T (n <ᵇ 2 ^ 8)} → Byte
  w n {p} = natToByte n (ℕ.<ᵇ⇒< n (2 ^ 8) p)

  bsEBFC : ByteString
  bsEBFC = w 0xEB ∷ w 0xFC ∷ []

  -- Logical operations: truncation vs. extension.
  _ : andByteString false (w 0xF0 ∷ w 0xFF ∷ []) (w 0x0F ∷ []) ≡ just (w 0x00 ∷ [])
  _ = refl

  _ : andByteString true (w 0xF0 ∷ w 0xFF ∷ []) (w 0x0F ∷ []) ≡ just (w 0x00 ∷ w 0xFF ∷ [])
  _ = refl

  _ : orByteString true (w 0x0F ∷ []) (w 0xF0 ∷ w 0x12 ∷ []) ≡ just (w 0xFF ∷ w 0x12 ∷ [])
  _ = refl

  _ : xorByteString false (w 0xFF ∷ w 0x12 ∷ []) (w 0x0F ∷ []) ≡ just (w 0xF0 ∷ [])
  _ = refl

  _ : complementByteString (w 0xF0 ∷ w 0x00 ∷ []) ≡ just (w 0x0F ∷ w 0xFF ∷ [])
  _ = refl

  -- Shifts.
  _ : shiftByteString bsEBFC (+ 5) ≡ just (w 0x7F ∷ w 0x80 ∷ [])
  _ = refl

  _ : shiftByteString bsEBFC ℤ.-[1+ 4 ] ≡ just (w 0x07 ∷ w 0x5F ∷ [])
  _ = refl

  _ : shiftByteString bsEBFC (+ 16) ≡ just (w 0x00 ∷ w 0x00 ∷ [])
  _ = refl

  _ : shiftByteString bsEBFC (+ 0) ≡ just bsEBFC
  _ = refl

  -- Rotations.
  _ : rotateByteString bsEBFC (+ 5) ≡ just (w 0x7F ∷ w 0x9D ∷ [])
  _ = refl

  _ : rotateByteString bsEBFC ℤ.-[1+ 4 ] ≡ just (w 0xE7 ∷ w 0x5F ∷ [])
  _ = refl

  _ : rotateByteString bsEBFC (+ 21) ≡ just (w 0x7F ∷ w 0x9D ∷ [])
  _ = refl

  _ : rotateByteString bsEBFC (+ 16) ≡ just bsEBFC
  _ = refl

  -- The amount must fit in a signed 64-bit integer.
  _ : shiftByteString bsEBFC (+ (2 ^ 63 ∸ 1)) ≡ just (w 0x00 ∷ w 0x00 ∷ [])
  _ = refl

  _ : shiftByteString bsEBFC (+ (2 ^ 63)) ≡ nothing
  _ = refl

  _ : rotateByteString bsEBFC ℤ.-[1+ 2 ^ 63 ] ≡ nothing
  _ = refl

  -- Counting and searching.
  _ : countSetBits bsEBFC ≡ just (+ 12)
  _ = refl

  _ : findFirstSetBit bsEBFC ≡ just (+ 2)
  _ = refl

  _ : findFirstSetBit (w 0x00 ∷ w 0x00 ∷ []) ≡ just (ℤ.-[1+ 0 ])
  _ = refl

  -- Reading and writing bits; bit 0 is in the last byte.
  _ : readBit bsEBFC (+ 2) ≡ just true
  _ = refl

  _ : readBit bsEBFC (+ 15) ≡ just true
  _ = refl

  _ : readBit bsEBFC (+ 16) ≡ nothing
  _ = refl

  _ : writeBits (w 0x00 ∷ w 0x00 ∷ []) (+ 0 ∷ + 15 ∷ []) true
    ≡ just (w 0x80 ∷ w 0x01 ∷ [])
  _ = refl

  _ : writeBits bsEBFC (+ 2 ∷ + 16 ∷ []) false ≡ nothing
  _ = refl

  -- Slicing: negative arguments count as zero, out-of-`Int` ones fail.
  _ : sliceByteString ℤ.-[1+ 2 ] (+ 2) bsEBFC ≡ just bsEBFC
  _ = refl

  _ : sliceByteString (+ 1) (+ (2 ^ 63)) bsEBFC ≡ nothing
  _ = refl

  _ : sliceByteString (+ 1) (+ (2 ^ 63 ∸ 1)) bsEBFC ≡ just (w 0xFC ∷ [])
  _ = refl

  -- Indexing takes the ByteString first.
  _ : indexByteString bsEBFC (+ 1) ≡ just (+ 0xFC)
  _ = refl

  -- Zero is encoded in exactly `w` bytes.
  _ : integerToByteString true (+ 0) (+ 0) ≡ just []
  _ = refl

  _ : integerToByteString false (+ 2) (+ 0) ≡ just (w 0x00 ∷ w 0x00 ∷ [])
  _ = refl

  -- Replicating bytes.
  _ : replicateByte (+ 2) (+ 255) ≡ just (w 0xFF ∷ w 0xFF ∷ [])
  _ = refl

  _ : replicateByte (+ 2) (+ 256) ≡ nothing
  _ = refl
```
