---
title: Builtin.Binary
layout: page
---

This module defines bits, bytes and binary representations of natural numbers. They
underpin the ByteString library in `Builtin.ByteString.Base`, and with it the conversions
between integers and ByteStrings performed by the Cardano builtins.

```
module Builtin.Binary where
```

## Imports

```
open import Data.Bool using (Bool; true; false)
open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _^_; _<_; _≤_; _/_; _%_; _≡ᵇ_; z≤n; s≤s; s≤s⁻¹)
open import Data.Nat.DivMod
  using (m<n*o⇒m/o<n; m%n<n; m≡m%n+[m/n]*n; m*n%n≡0; [m+kn]%n≡m%n; m*n/n≡m; +-distrib-/; m/n<m)
open import Data.Nat.Properties
  using (*-comm; ≤-refl; <-≤-trans; +-monoˡ-<; *-monoʳ-≤; module ≤-Reasoning)
open import Data.Product using (_,_)
open import Data.Vec using (Vec; []; _∷_)
open import Function.Base using (_∘_; _$′_)
open import Function.Strict using (force; force-≡)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong; cong₂)
open import Relation.Nullary using (Dec)
open import Relation.Nullary.Decidable using (recompute; _×-dec_)

import Data.Bool as 𝔹
import Data.Vec.Properties as Vec
import Relation.Nullary.Decidable as Dec
```

## Bits

A bit is a boolean: `true` stands for 𝟷 and `false` for 𝟶. `Bits n` is a vector of `n`
bits. Bit vectors are little endian: position `i` holds the bit `bᵢ`, of weight `2ⁱ`. When
writing a bitstring we put the most significant bit on the left, as in `bₙ₋₁ ⋯ b₀`, so a
vector stores the bits in the reverse of their written order.

This convention is the one given by
[CIP-122](https://github.com/cardano-foundation/CIPs/tree/master/CIP-0122), which
introduced the bitwise ByteString builtins.

```
Bits : ℕ → Set
Bits n = Vec Bool n
```

## Representing Natural Numbers in Binary

```
bitVal : Bool → ℕ
bitVal false = 0
bitVal true  = 1

bitsToNat : ∀ {n} → Bits n → ℕ
bitsToNat []       = 0
bitsToNat (b ∷ bs) = bitVal b + 2 * bitsToNat bs
```

`bitsToNat` computes the value `b₀ + 2b₁ + ⋯ + 2ⁿ⁻¹bₙ₋₁` of a little-endian bit vector.
Its inverse, `natToBits len n`, produces exactly `len` bits: it pads with `false` bits
when `len` is larger than the minimum required to represent `n`, and truncates when it is
smaller. For this reason, `natToBits` is private and one should use the smart constructors
`binaryOf` and `binaryOfLen` instead.

`force x f` is `f x`, but evaluates `x` first. Without it, bit `i` would be left as an
unevaluated chain of `i` divisions, and checking an equality between bit vectors would
evaluate that chain anew for every bit.

```
private
  natToBits : (len : ℕ) → ℕ → Bits len
  natToBits zero      _ = []
  natToBits (suc len) k = (k % 2 ≡ᵇ 1) ∷ force (k / 2) (natToBits len)
```

For a natural number `n`, `BinaryOf n` is a representation of `n` in binary notation.

Design decision: instead of using intrinsic types like `Fin` to build the representation of
binary numerals, we prefer to use refinement types since they are computationally cheaper.

```
record BinaryOf (n : ℕ) : Set where
  constructor binary
  field
    len      : ℕ
    bits     : Bits len
    .correct : bitsToNat bits ≡ n
    -- ^ The proof is irrelevant because we don't want it to be evaluated at
    -- Agda compile-time or Agda runtime.
```

## Byte

A byte is a record of eight bits, from the least significant `b₁` to the most significant
`b₈`, so that its value is `b₁ + 2b₂ + ⋯ + 128b₈`. 

`natToByte` and `byteToNat` convert between bytes and the numbers from 0 to 255.

### `Byte` vs. `Bits 8`

`Byte` and `Bits 8` are isomorphic, via `bitsToByte` and `byteToBits`, but they behave
differently in proofs. `Byte` is a record, so it has [eta](https://agda.readthedocs.io/en/stable/language/record-types.html#eta-expansion):
every `b : Byte` is definitionally `byte (b₁ b) ⋯ (b₈ b)`, and functions defined by
matching on `byte`, such as `mapByte` and `zipWithByte`, reduce even when `b` is a variable.
Their properties follow bit by bit from the corresponding facts about `Bool`, with no induction.
A variable `bs : Bits 8`, on the other hand, does not reduce until it is split into its
eight elements, and the `Vec` operations on it are recursive in the length. `Bits n`
has the advantage of being generic in the width: `bitsToNat`, `natToBits` and their
properties apply to any number of bits, including bit vectors spanning several bytes.

We therefore use `Byte` as the element type of ByteStrings and for operations that act
on the bits of a single byte, and `Bits n` for the numeric value of bits and for
anything that spans several bytes or is generic in the width. Arithmetic on a single
byte reuses the `Bits` machinery through `byteToBits`, as in `byteToNat`.

```
record Byte : Set where
  constructor byte
  field
    b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ : Bool

{-# FOREIGN GHC import FFI.ByteString #-}
{-# COMPILE GHC Byte = data Byte (Byte) #-}

bitsToByte : Bits 8 → Byte
bitsToByte (x₁ ∷ x₂ ∷ x₃ ∷ x₄ ∷ x₅ ∷ x₆ ∷ x₇ ∷ x₈ ∷ []) =
  byte x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈

byteToBits : Byte → Bits 8
byteToBits (byte b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈) =
  b₁ ∷ b₂ ∷ b₃ ∷ b₄ ∷ b₅ ∷ b₆ ∷ b₇ ∷ b₈ ∷ []

natToByte : (n : ℕ) → .(n < 2 ^ 8) → Byte
natToByte n _ = bitsToByte $′ natToBits 8 n

byteToNat : Byte → ℕ
byteToNat = bitsToNat ∘ byteToBits
```

Bitwise operations on bytes act on each of the eight bits independently. They are the
building blocks of the logical builtins: `fillByte b` is the byte whose bits are all `b`
(that is, `0xFF` or `0x00`), `mapByte f` applies `f` to every bit (as in
`complementByteString`), and `zipWithByte f` combines corresponding bits of two bytes (as
in `andByteString`, `orByteString` and `xorByteString`).

```
fillByte : Bool → Byte
fillByte b = byte b b b b b b b b

mapByte : (Bool → Bool) → Byte → Byte
mapByte f (byte b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈) =
  byte (f b₁) (f b₂) (f b₃) (f b₄) (f b₅) (f b₆) (f b₇) (f b₈)

zipWithByte : (Bool → Bool → Bool) → Byte → Byte → Byte
zipWithByte f (byte a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈) (byte b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈) =
  byte (f a₁ b₁) (f a₂ b₂) (f a₃ b₃) (f a₄ b₄) (f a₅ b₅) (f a₆ b₆) (f a₇ b₇) (f a₈ b₈)
```

### Decidable Equality for Byte

```
_≟_ : (x y : Byte) → Dec (x ≡ y)
byte a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ ≟ byte b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ =
  Dec.map′
    (λ { (refl , refl , refl , refl , refl , refl , refl , refl) → refl })
    (λ { refl → refl , refl , refl , refl , refl , refl , refl , refl })
    (a₁ 𝔹.≟ b₁ ×-dec a₂ 𝔹.≟ b₂ ×-dec a₃ 𝔹.≟ b₃ ×-dec a₄ 𝔹.≟ b₄ ×-dec
     a₅ 𝔹.≟ b₅ ×-dec a₆ 𝔹.≟ b₆ ×-dec a₇ 𝔹.≟ b₇ ×-dec a₈ 𝔹.≟ b₈)
```

## Properties of Binary Representations

Helper lemma for `bitVal` and modulo 2 operation.

```
private
  bitVal-%2 : ∀ k → bitVal (k % 2 ≡ᵇ 1) ≡ k % 2
  bitVal-%2 k with k % 2 | m%n<n k 2
  ... | 0                | _ = refl
  ... | 1                | _ = refl
  ... | suc (suc _) | s≤s (s≤s ())
```

`bitsToByte` and `byteToBits` are mutual inverses.

```
bitsToByte-byteToBits : ∀ b → bitsToByte (byteToBits b) ≡ b
bitsToByte-byteToBits _ = refl

byteToBits-bitsToByte : ∀ bs → byteToBits (bitsToByte bs) ≡ bs
byteToBits-bitsToByte (_ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ []) = refl
```

`bitsToNat` is the left inverse of `natToBits`:

```
bitsToNat-natToBits : ∀ len k → k < 2 ^ len → bitsToNat (natToBits len k) ≡ k
bitsToNat-natToBits zero    zero (s≤s z≤n) = refl
bitsToNat-natToBits (suc len) k k<
  rewrite force-≡ (k / 2) (natToBits len)
        | bitsToNat-natToBits len (k / 2)
            (m<n*o⇒m/o<n {k} {2 ^ len} {2} (subst (k <_) (*-comm 2 (2 ^ len)) k<))
        | bitVal-%2 k
        | *-comm 2 (k / 2)
        = sym (m≡m%n+[m/n]*n k 2)
```

`bitsToNat` is also the right inverse of `natToBits`:

```
private
  -- The lowest bit of `bitVal b + 2 * x` is `b` ...
  parity : ∀ b x → ((bitVal b + 2 * x) % 2 ≡ᵇ 1) ≡ b
  parity false x =
    cong (_≡ᵇ 1) (trans (cong (_% 2) (*-comm 2 x)) (m*n%n≡0 x 2))
  parity true  x =
    cong (_≡ᵇ 1) (trans (cong (λ r → (1 + r) % 2) (*-comm 2 x)) ([m+kn]%n≡m%n 1 x 2))

  -- ... and the remaining bits are `x`.
  half : ∀ b x → (bitVal b + 2 * x) / 2 ≡ x
  half false x = trans (cong (_/ 2) (*-comm 2 x)) (m*n/n≡m x 2)
  half true  x =
    trans (cong (λ r → (1 + r) / 2) (*-comm 2 x))
          (trans (+-distrib-/ 1 (x * 2) 1%2+x*2%2<2) (cong (1 / 2 +_) (m*n/n≡m x 2)))
    where
      1%2+x*2%2<2 : 1 % 2 + x * 2 % 2 < 2
      1%2+x*2%2<2 = subst (λ r → 1 % 2 + r < 2) (sym (m*n%n≡0 x 2)) (s≤s (s≤s z≤n))

natToBits-bitsToNat : ∀ len bs → natToBits len (bitsToNat bs) ≡ bs
natToBits-bitsToNat zero      []       = refl
natToBits-bitsToNat (suc len) (b ∷ bs) =
  cong₂ _∷_ (parity b x)
            (trans (force-≡ _ (natToBits len))
                   (trans (cong (natToBits len) (half b x)) (natToBits-bitsToNat len bs)))
  where
    x = bitsToNat bs
```

`natToBits len` is injective on numbers that fit in `len` bits: different numbers get
different bit representations.

```
natToBits-injective
  : ∀ len {n m}
  → n < 2 ^ len
  → m < 2 ^ len
  → natToBits len n ≡ natToBits len m
  → n ≡ m
natToBits-injective len {n} {m} n< m< eq =
  trans (sym (bitsToNat-natToBits len n n<))
        (trans (cong bitsToNat eq) (bitsToNat-natToBits len m m<))
```

`byteToNat` is injective: different bytes have different numeric values.

```
byteToNat-injective : ∀ {b₁ b₂} → byteToNat b₁ ≡ byteToNat b₂ → b₁ ≡ b₂
byteToNat-injective {b₁} {b₂} eq =
  cong bitsToByte {byteToBits b₁} {byteToBits b₂}
    (trans (sym (natToBits-bitsToNat 8 (byteToBits b₁)))
           (trans (cong (natToBits 8) eq) (natToBits-bitsToNat 8 (byteToBits b₂))))
```

For a given length, the bits of a `BinaryOf n` are determined by `n`: they are exactly
`natToBits len n`.

```
bits-canonical
  : ∀ {n} (x : BinaryOf n)
  → BinaryOf.bits x ≡ natToBits (BinaryOf.len x) n
bits-canonical {n} (binary l bs p) =
  recompute (Vec.≡-dec 𝔹._≟_ bs (natToBits l n))
            (trans (sym (natToBits-bitsToNat l bs)) (cong (natToBits l) p))
```

`bitLength n` is the number of bits needed to write `n` in binary, taking `0` to need one
bit. It halves `n` until fewer than two remain. The first argument of `bitLengthAcc` bounds
the number of halvings, so that the recursion is structural; `n` itself is always enough.

We do not use `⌊log₂_⌋` from the standard library because it is defined in terms of `⌊_/2⌋`,
which takes `n / 2` steps to compute and is therefore unusable on large numbers. In contrast,
`_/_` is implemented by a builtin.

```
private
  bitLengthAcc : ℕ → ℕ → ℕ
  bitLengthAcc (suc fuel) n@(suc (suc _)) = suc (bitLengthAcc fuel (n / 2))
  bitLengthAcc _          _               = 1

bitLength : ℕ → ℕ
bitLength n = bitLengthAcc n n
```

Every `n` fits in `bitLength n` bits.

```
private
  n<2*[1+n/2] : ∀ n → n < 2 * suc (n / 2)
  n<2*[1+n/2] n = begin-strict
    n                   ≡⟨ m≡m%n+[m/n]*n n 2 ⟩
    n % 2 + n / 2 * 2   <⟨ +-monoˡ-< (n / 2 * 2) (m%n<n n 2) ⟩
    suc (n / 2) * 2     ≡⟨ *-comm (suc (n / 2)) 2 ⟩
    2 * suc (n / 2)     ∎
    where open ≤-Reasoning

  n<2^bitLengthAcc : ∀ fuel n → n ≤ fuel → n < 2 ^ bitLengthAcc fuel n
  n<2^bitLengthAcc zero       zero            _   = s≤s z≤n
  n<2^bitLengthAcc (suc _)    zero            _   = s≤s z≤n
  n<2^bitLengthAcc (suc _)    (suc zero)      _   = s≤s (s≤s z≤n)
  n<2^bitLengthAcc (suc fuel) n@(suc (suc _)) n≤f =
    <-≤-trans (n<2*[1+n/2] n) (*-monoʳ-≤ 2 (n<2^bitLengthAcc fuel (n / 2) n/2≤fuel))
    where
      n/2≤fuel : n / 2 ≤ fuel
      n/2≤fuel = s≤s⁻¹ (<-≤-trans (m/n<m n 2 (s≤s (s≤s z≤n))) n≤f)

n<2^bitLength : ∀ n → n < 2 ^ bitLength n
n<2^bitLength n = n<2^bitLengthAcc n n ≤-refl
```

## Smart Constructors for `BinaryOf`

`binaryOfLen len k` represents `k` using exactly `len` bits; the bound `k < 2 ^ len`
guarantees that no bits are truncated. `binaryOf n` uses the minimal number of bits,
`bitLength n`, so `0` is represented by a single `false` bit.

```
binaryOfLen : (len k : ℕ) → .(k < 2 ^ len) → BinaryOf k
binaryOfLen len k k< =
  binary len (natToBits len k) (bitsToNat-natToBits len k k<)

binaryOf : (n : ℕ) → BinaryOf n
binaryOf n = binaryOfLen (bitLength n) n (n<2^bitLength n)
```

Some tests. The last one would not terminate in reasonable time with a unary `⌊_/2⌋`:

```
private
  _ : bitLength 0 ≡ 1
  _ = refl

  _ : bitLength 255 ≡ 8
  _ = refl

  _ : bitLength 256 ≡ 9
  _ = refl

  _ : bitLength (2 ^ 4096) ≡ 4097
  _ = refl
```
