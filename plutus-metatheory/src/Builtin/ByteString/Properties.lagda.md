---
title: Builtin.ByteString.Properties
layout: page
---

```
module Builtin.ByteString.Properties where
```

Properties of the ByteString library that the ByteString builtins are defined in terms of:

* round trips between natural numbers and their little- and big-endian ByteString
  encodings, which justify `integerToByteString` and `byteStringToInteger` being mutually
  inverse;
* algebraic laws of the logical operations, such as commutativity and De Morgan's laws;
* laws for shifts, rotations, counting and searching, first on bit vectors and then for
  ByteStrings.

The laws are stated for the pure definitions in `Builtin.ByteString.Base`. The builtins in
`Builtin.ByteString` apply these after checking the bounds on their arguments.

## Imports

```
open import Data.Bool using (Bool; true; false; not; _∧_; _∨_; _xor_)
open import Data.Bool.Properties using (not-involutive; ∧-comm; ∨-comm)
open import Data.Fin using (Fin)
open import Data.Integer using (-[1+_]) renaming (+_ to pos)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat
  using (ℕ; zero; suc; _+_; _∸_; _*_; _^_; _%_; _/_; _⊓_; _⊔_; _<_; _≤_; z≤n; s≤s)
open import Data.Nat.DivMod
  using (m%n<n; m%n%n≡m%n; m<n⇒m%n≡m; n%n≡0; %-distribˡ-+; [m+n]%n≡m%n)
open import Data.Nat.Properties
  using (+-assoc; *-assoc; *-distribˡ-+; +-identityʳ; ≤ᵇ⇒≤)
open import Data.Product using (Σ; _,_)
open import Data.Vec using (Vec; []; _∷_)
open import Function.Base using (const)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable using (recompute)

import Data.Fin as Fin
import Data.Fin.Properties as Fin
import Data.Integer as ℤ
import Data.List as L
import Data.Nat as ℕ
import Data.Nat.Properties as ℕₚ
import Data.Vec as Vec
import Data.Vec.Properties as Vec

open import Builtin.Binary
  using (Bits; Byte; byte; bitVal; bitsToNat; bitsToByte; byteToBits; byteToNat;
         byteToBits-bitsToByte; fillByte; mapByte; zipWithByte;
         BinaryOf; binary; binaryOf; binaryOfLen)
open import Builtin.ByteString.Base
  using (ByteString; []; _∷_; _++_; length; reverseAcc; reverse; map; replicate;
         padTo; bitsToByteStringLE;
         natToByteStringLE; natToByteStringBE; natToByteStringLenLE; natToByteStringLenBE;
         byteStringToNatLE; byteStringToNatBE;
         toVec; fromVec; reverseVecAcc; reverseVec; toBits; fromBits;
         groupBytes; onBits; zipWithExtend;
         dropBits; shiftLeft; shiftRight; rotateLeft; rotateRight;
         popCount; findFirstSet; setBits;
         bitAnd; bitOr; bitXor; complement; shift; rotate; countBits; findFirstBit)
```

## Concatenation and Reversal

Standard list lemmas for ByteStrings. `reverse-involutive` is used to transfer results
about little-endian encodings to big-endian ones.

```
++-identityʳ : ∀ xs → xs ++ [] ≡ xs
++-identityʳ []       = refl
++-identityʳ (x ∷ xs) = cong (x ∷_) (++-identityʳ xs)

++-assoc : ∀ xs ys zs → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc []       ys zs = refl
++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

reverseAcc-++ : ∀ acc xs → reverseAcc acc xs ≡ reverse xs ++ acc
reverseAcc-++ acc []       = refl
reverseAcc-++ acc (x ∷ xs) =
  trans (reverseAcc-++ (x ∷ acc) xs)
        (sym (trans (cong (_++ acc) (reverseAcc-++ (x ∷ []) xs))
                    (++-assoc (reverse xs) (x ∷ []) acc)))

private
  reverse-reverseAcc : ∀ acc xs → reverse (reverseAcc acc xs) ≡ reverse acc ++ xs
  reverse-reverseAcc acc []       = sym (++-identityʳ (reverse acc))
  reverse-reverseAcc acc (x ∷ xs) =
    trans (reverse-reverseAcc (x ∷ acc) xs)
          (trans (cong (_++ xs) (reverseAcc-++ (x ∷ []) acc))
                 (++-assoc (reverse acc) (x ∷ []) xs))

reverse-involutive : ∀ xs → reverse (reverse xs) ≡ xs
reverse-involutive = reverse-reverseAcc []
```

## Bits

Lemmas about the value `bitsToNat` of a bit vector.

`bitsToNat` of a concatenation: the bits of the second part are shifted by the length of
the first.

```
bitsToNat-++
  : ∀ {m n} (xs : Bits m) (ys : Bits n)
  → bitsToNat (xs Vec.++ ys) ≡ bitsToNat xs + 2 ^ m * bitsToNat ys
bitsToNat-++ []       ys = sym (+-identityʳ (bitsToNat ys))
bitsToNat-++ {suc m} (x ∷ xs) ys = begin
  bitVal x + 2 * bitsToNat (xs Vec.++ ys)
    ≡⟨ cong (λ r → bitVal x + 2 * r) (bitsToNat-++ xs ys) ⟩
  bitVal x + 2 * (a + p * y)
    ≡⟨ cong (bitVal x +_) (*-distribˡ-+ 2 a (p * y)) ⟩
  bitVal x + (2 * a + 2 * (p * y))
    ≡⟨ sym (+-assoc (bitVal x) (2 * a) (2 * (p * y))) ⟩
  bitVal x + 2 * a + 2 * (p * y)
    ≡⟨ cong (bitVal x + 2 * a +_) (sym (*-assoc 2 p y)) ⟩
  bitVal x + 2 * a + 2 * p * y
    ∎
  where
    open ≡-Reasoning
    a = bitsToNat xs
    p = 2 ^ m
    y = bitsToNat ys
```

Padding with high zero bits does not change the value.

```
bitsToNat-padTo : ∀ m {k} (bs : Bits k) → k ≤ m → bitsToNat (padTo m bs) ≡ bitsToNat bs
bitsToNat-padTo zero    []       _         = refl
bitsToNat-padTo (suc m) []       _         = cong (2 *_) (bitsToNat-padTo m [] z≤n)
bitsToNat-padTo (suc m) (b ∷ bs) (s≤s k≤m) =
  cong (λ r → bitVal b + 2 * r) (bitsToNat-padTo m bs k≤m)
```

The bits of a `BinaryOf n` denote `n`. The `correct` field is irrelevant, so we recompute
it from decidable equality (matching on the constructor, as irrelevant projections are
unsafe).

```
bitsToNat-bits : ∀ {n} (x : BinaryOf n) → bitsToNat (BinaryOf.bits x) ≡ n
bitsToNat-bits (binary _ bs p) = recompute (bitsToNat bs ℕ.≟ _) p
```

## Bits to ByteString and back

Reading back the little-endian ByteString built from some bits yields the number those
bits denote, including when the last byte is padded.

```
private
  -- The final, padded byte (fewer than 8 bits left).
  lastByte
    : ∀ {k} (bs : Bits k) → k ≤ 8
    → byteToNat (bitsToByte (padTo 8 bs)) + 256 * 0 ≡ bitsToNat bs
  lastByte bs k≤8 =
    trans (+-identityʳ _)
          (trans (cong bitsToNat (byteToBits-bitsToByte (padTo 8 bs)))
                 (bitsToNat-padTo 8 bs k≤8))

byteStringToNatLE-bitsToByteStringLE
  : ∀ {len} (bs : Bits len) → byteStringToNatLE (bitsToByteStringLE bs) ≡ bitsToNat bs
byteStringToNatLE-bitsToByteStringLE [] = refl
byteStringToNatLE-bitsToByteStringLE (b₁ ∷ b₂ ∷ b₃ ∷ b₄ ∷ b₅ ∷ b₆ ∷ b₇ ∷ b₈ ∷ bs) =
  trans (cong (λ r → byteToNat (bitsToByte firstBits) + 256 * r)
              (byteStringToNatLE-bitsToByteStringLE bs))
        (sym (bitsToNat-++ firstBits bs))
  where firstBits = b₁ ∷ b₂ ∷ b₃ ∷ b₄ ∷ b₅ ∷ b₆ ∷ b₇ ∷ b₈ ∷ []
byteStringToNatLE-bitsToByteStringLE bs@(_ ∷ []) =
  lastByte bs (≤ᵇ⇒≤ _ 8 _)
byteStringToNatLE-bitsToByteStringLE bs@(_ ∷ _ ∷ []) =
  lastByte bs (≤ᵇ⇒≤ _ 8 _)
byteStringToNatLE-bitsToByteStringLE bs@(_ ∷ _ ∷ _ ∷ []) =
  lastByte bs (≤ᵇ⇒≤ _ 8 _)
byteStringToNatLE-bitsToByteStringLE bs@(_ ∷ _ ∷ _ ∷ _ ∷ []) =
  lastByte bs (≤ᵇ⇒≤ _ 8 _)
byteStringToNatLE-bitsToByteStringLE bs@(_ ∷ _ ∷ _ ∷ _ ∷ _ ∷ []) =
  lastByte bs (≤ᵇ⇒≤ _ 8 _)
byteStringToNatLE-bitsToByteStringLE bs@(_ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ []) =
  lastByte bs (≤ᵇ⇒≤ _ 8 _)
byteStringToNatLE-bitsToByteStringLE bs@(_ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ []) =
  lastByte bs (≤ᵇ⇒≤ _ 8 _)
```

## Round Trips: Natural Number → ByteString → Natural Number

Decoding the encoding of a natural number gives back that number, for both byte orders.
These are the facts behind `byteStringToInteger e (integerToByteString e w n) ≡ n` for the
inputs on which `integerToByteString` succeeds.

Minimal-width encoding:

```
byteStringToNatLE-natToByteStringLE
  : ∀ n .(p : n < 2 ^ 65536) → byteStringToNatLE (natToByteStringLE n p) ≡ n
byteStringToNatLE-natToByteStringLE n _ =
  trans (byteStringToNatLE-bitsToByteStringLE (BinaryOf.bits (binaryOf n)))
        (bitsToNat-bits (binaryOf n))

byteStringToNatBE-natToByteStringBE
  : ∀ n .(p : n < 2 ^ 65536) → byteStringToNatBE (natToByteStringBE n p) ≡ n
byteStringToNatBE-natToByteStringBE n p =
  trans (cong byteStringToNatLE (reverse-involutive (natToByteStringLE n p)))
        (byteStringToNatLE-natToByteStringLE n p)
```

Fixed-width encoding, `w` bytes:

```
byteStringToNatLE-natToByteStringLenLE
  : ∀ w n .(p : n < 2 ^ (8 * w)) → byteStringToNatLE (natToByteStringLenLE w n p) ≡ n
byteStringToNatLE-natToByteStringLenLE w n p =
  trans (byteStringToNatLE-bitsToByteStringLE (BinaryOf.bits (binaryOfLen (8 * w) n p)))
        (bitsToNat-bits (binaryOfLen (8 * w) n p))

byteStringToNatBE-natToByteStringLenBE
  : ∀ w n .(p : n < 2 ^ (8 * w)) → byteStringToNatBE (natToByteStringLenBE w n p) ≡ n
byteStringToNatBE-natToByteStringLenBE w n p =
  trans (cong byteStringToNatLE (reverse-involutive (natToByteStringLenLE w n p)))
        (byteStringToNatLE-natToByteStringLenLE w n p)
```

## Bitwise Operations

Properties of the pure building blocks behind the bitwise operations.

### Bytes

Bitwise operations on single bytes inherit the laws of the corresponding operations on
booleans, bit by bit.

```
private
  byte-cong
    : ∀ {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ : Bool}
    → a₁ ≡ b₁ → a₂ ≡ b₂ → a₃ ≡ b₃ → a₄ ≡ b₄ → a₅ ≡ b₅ → a₆ ≡ b₆ → a₇ ≡ b₇ → a₈ ≡ b₈
    → byte a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ ≡ byte b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈
  byte-cong refl refl refl refl refl refl refl refl = refl

  not-∧ : ∀ a b → not (a ∧ b) ≡ not a ∨ not b
  not-∧ true  _ = refl
  not-∧ false _ = refl

  not-∨ : ∀ a b → not (a ∨ b) ≡ not a ∧ not b
  not-∨ true  _ = refl
  not-∨ false _ = refl

mapByte-involutive
  : ∀ {f : Bool → Bool} → (∀ b → f (f b) ≡ b) → ∀ x → mapByte f (mapByte f x) ≡ x
mapByte-involutive inv (byte b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈) =
  byte-cong (inv b₁) (inv b₂) (inv b₃) (inv b₄) (inv b₅) (inv b₆) (inv b₇) (inv b₈)

zipWithByte-comm
  : ∀ {f : Bool → Bool → Bool} → (∀ a b → f a b ≡ f b a)
  → ∀ x y → zipWithByte f x y ≡ zipWithByte f y x
zipWithByte-comm c (byte a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈) (byte b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈) =
  byte-cong (c a₁ b₁) (c a₂ b₂) (c a₃ b₃) (c a₄ b₄)
            (c a₅ b₅) (c a₆ b₆) (c a₇ b₇) (c a₈ b₈)

mapByte-zipWithByte
  : ∀ {g : Bool → Bool} {f f′ : Bool → Bool → Bool}
  → (∀ a b → g (f a b) ≡ f′ (g a) (g b))
  → ∀ x y → mapByte g (zipWithByte f x y) ≡ zipWithByte f′ (mapByte g x) (mapByte g y)
mapByte-zipWithByte h (byte a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈) (byte b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈) =
  byte-cong (h a₁ b₁) (h a₂ b₂) (h a₃ b₃) (h a₄ b₄)
            (h a₅ b₅) (h a₆ b₆) (h a₇ b₇) (h a₈ b₈)
```

### Byte-wise Operations on ByteStrings

Laws for `map` and `zipWithExtend`, from which the laws of the logical operations follow.

```
length-map : ∀ f bs → length (map f bs) ≡ length bs
length-map f []       = refl
length-map f (_ ∷ bs) = cong suc (length-map f bs)

map-involutive : ∀ {g : Byte → Byte} → (∀ x → g (g x) ≡ x) → ∀ bs → map g (map g bs) ≡ bs
map-involutive inv []       = refl
map-involutive inv (x ∷ bs) = cong₂ _∷_ (inv x) (map-involutive inv bs)

zipWithExtend-comm
  : ∀ {f : Byte → Byte → Byte} → (∀ x y → f x y ≡ f y x)
  → ∀ e p xs ys → zipWithExtend f e p xs ys ≡ zipWithExtend f e p ys xs
zipWithExtend-comm c e     p []       []       = refl
zipWithExtend-comm c e     p (x ∷ xs) (y ∷ ys) =
  cong₂ _∷_ (c x y) (zipWithExtend-comm c e p xs ys)
zipWithExtend-comm c false p []       (_ ∷ _)  = refl
zipWithExtend-comm c false p (_ ∷ _)  []       = refl
zipWithExtend-comm c true  p []       (y ∷ ys) =
  cong₂ _∷_ (c p y) (zipWithExtend-comm c true p [] ys)
zipWithExtend-comm c true  p (x ∷ xs) []       =
  cong₂ _∷_ (c x p) (zipWithExtend-comm c true p xs [])
```

Without extension the result is as long as the shorter input, with extension as long as
the longer one.

```
length-zipWithExtend-false
  : ∀ f p xs ys → length (zipWithExtend f false p xs ys) ≡ length xs ⊓ length ys
length-zipWithExtend-false f p []       []       = refl
length-zipWithExtend-false f p (_ ∷ xs) (_ ∷ ys) =
  cong suc (length-zipWithExtend-false f p xs ys)
length-zipWithExtend-false f p []       (_ ∷ _)  = refl
length-zipWithExtend-false f p (_ ∷ _)  []       = refl

length-zipWithExtend-true
  : ∀ f p xs ys → length (zipWithExtend f true p xs ys) ≡ length xs ⊔ length ys
length-zipWithExtend-true f p []       []       = refl
length-zipWithExtend-true f p (_ ∷ xs) (_ ∷ ys) =
  cong suc (length-zipWithExtend-true f p xs ys)
length-zipWithExtend-true f p []       (_ ∷ ys) =
  cong suc (length-zipWithExtend-true f p [] ys)
length-zipWithExtend-true f p (_ ∷ xs) []       =
  cong suc (trans (length-zipWithExtend-true f p xs []) (ℕₚ.⊔-identityʳ (length xs)))
```

A byte-wise map distributes over `zipWithExtend`, provided it maps the padding byte too.

```
map-zipWithExtend
  : ∀ {g : Byte → Byte} {f f′ : Byte → Byte → Byte}
  → (∀ x y → g (f x y) ≡ f′ (g x) (g y))
  → ∀ e p xs ys
  → map g (zipWithExtend f e p xs ys) ≡ zipWithExtend f′ e (g p) (map g xs) (map g ys)
map-zipWithExtend h e     p []       []       = refl
map-zipWithExtend h e     p (x ∷ xs) (y ∷ ys) =
  cong₂ _∷_ (h x y) (map-zipWithExtend h e p xs ys)
map-zipWithExtend h false p []       (_ ∷ _)  = refl
map-zipWithExtend h false p (_ ∷ _)  []       = refl
map-zipWithExtend h true  p []       (y ∷ ys) =
  cong₂ _∷_ (h p y) (map-zipWithExtend h true p [] ys)
map-zipWithExtend h true  p (x ∷ xs) []       =
  cong₂ _∷_ (h x p) (map-zipWithExtend h true p xs [])
```

#### The Logical Operations

The logical operations are commutative, complement is an involution, and De Morgan's laws
hold for both truncation and extension (the padding bytes are swapped as well).

```
private
  xor-comm : ∀ a b → a xor b ≡ b xor a
  xor-comm true  true  = refl
  xor-comm true  false = refl
  xor-comm false true  = refl
  xor-comm false false = refl

bitAnd-comm : ∀ e xs ys → bitAnd e xs ys ≡ bitAnd e ys xs
bitAnd-comm e = zipWithExtend-comm (zipWithByte-comm ∧-comm) e (fillByte true)

bitOr-comm : ∀ e xs ys → bitOr e xs ys ≡ bitOr e ys xs
bitOr-comm e = zipWithExtend-comm (zipWithByte-comm ∨-comm) e (fillByte false)

bitXor-comm : ∀ e xs ys → bitXor e xs ys ≡ bitXor e ys xs
bitXor-comm e = zipWithExtend-comm (zipWithByte-comm xor-comm) e (fillByte false)

length-bitAnd-false
  : ∀ xs ys → length (bitAnd false xs ys) ≡ length xs ⊓ length ys
length-bitAnd-false = length-zipWithExtend-false (zipWithByte _∧_) (fillByte true)

length-bitAnd-true
  : ∀ xs ys → length (bitAnd true xs ys) ≡ length xs ⊔ length ys
length-bitAnd-true = length-zipWithExtend-true (zipWithByte _∧_) (fillByte true)

length-complement : ∀ bs → length (complement bs) ≡ length bs
length-complement = length-map (mapByte not)

complement-involutive
  : ∀ bs → complement (complement bs) ≡ bs
complement-involutive =
  map-involutive {g = mapByte not} (mapByte-involutive {f = not} not-involutive)

complement-bitAnd
  : ∀ e xs ys
  → complement (bitAnd e xs ys)
  ≡ bitOr e (complement xs) (complement ys)
complement-bitAnd e =
  map-zipWithExtend {g = mapByte not} {f = zipWithByte _∧_} {f′ = zipWithByte _∨_}
    (mapByte-zipWithByte {g = not} {f = _∧_} {f′ = _∨_} not-∧) e (fillByte true)

complement-bitOr
  : ∀ e xs ys
  → complement (bitOr e xs ys)
  ≡ bitAnd e (complement xs) (complement ys)
complement-bitOr e =
  map-zipWithExtend {g = mapByte not} {f = zipWithByte _∨_} {f′ = zipWithByte _∧_}
    (mapByte-zipWithByte {g = not} {f = _∨_} {f′ = _∧_} not-∨) e (fillByte false)
```

### Bit-level View

`toBits` and `fromBits` are inverse, in the sense that converting a ByteString to its bits
and back gives the original ByteString. The other direction holds only up to the length
index, so it is stated through `onBits`.

First, `reverseVec` agrees with the standard library's `reverse`, and is therefore its own
inverse. We compare the two as lists, where the length does not appear in the type.

```
toList-reverseVecAcc
  : ∀ {A : Set} {m n k} .(eq : m + n ≡ k) (xs : Vec A m) (acc : Vec A n)
  → Vec.toList (reverseVecAcc eq xs acc) ≡ Vec.toList xs L.ʳ++ Vec.toList acc
toList-reverseVecAcc eq []       acc = Vec.toList-cast eq acc
toList-reverseVecAcc eq (x ∷ xs) acc = toList-reverseVecAcc _ xs (x ∷ acc)

reverseVec-reverse : ∀ {A : Set} {n} (xs : Vec A n) → reverseVec xs ≡ Vec.reverse xs
reverseVec-reverse {n = n} xs =
  trans (sym (Vec.cast-is-id refl (reverseVec xs)))
        (Vec.toList-injective refl (reverseVec xs) (Vec.reverse xs)
          (trans (toList-reverseVecAcc (+-identityʳ n) xs [])
                 (sym (Vec.toList-reverse xs))))

reverseVec-involutive
  : ∀ {A : Set} {n} (xs : Vec A n) → reverseVec (reverseVec xs) ≡ xs
reverseVec-involutive xs = begin
  reverseVec (reverseVec xs)    ≡⟨ reverseVec-reverse (reverseVec xs) ⟩
  Vec.reverse (reverseVec xs)   ≡⟨ cong Vec.reverse (reverseVec-reverse xs) ⟩
  Vec.reverse (Vec.reverse xs)  ≡⟨ Vec.reverse-involutive xs ⟩
  xs                            ∎
  where open ≡-Reasoning
```

```
fromVec-toVec : ∀ bs → fromVec (toVec bs) ≡ bs
fromVec-toVec []       = refl
fromVec-toVec (b ∷ bs) = cong (b ∷_) (fromVec-toVec bs)

length-fromVec : ∀ {n} (v : Vec Byte n) → length (fromVec v) ≡ n
length-fromVec []      = refl
length-fromVec (_ ∷ v) = cong suc (length-fromVec v)

private
  consΣ : Byte → Σ ℕ (Vec Byte) → Σ ℕ (Vec Byte)
  consΣ b (k , w) = suc k , b ∷ w

  -- `toVec ∘ fromVec` is the identity, up to the length index.
  toVec-fromVec
    : ∀ {n} (v : Vec Byte n)
    → _≡_ {A = Σ ℕ (Vec Byte)} (length (fromVec v) , toVec (fromVec v)) (n , v)
  toVec-fromVec []      = refl
  toVec-fromVec (b ∷ v) = cong (consΣ b) (toVec-fromVec v)

concat-groupBytes
  : ∀ n (bits : Bits (n * 8)) → Vec.concat (Vec.map byteToBits (groupBytes n bits)) ≡ bits
concat-groupBytes zero    []                                         = refl
concat-groupBytes (suc n) (b₁ ∷ b₂ ∷ b₃ ∷ b₄ ∷ b₅ ∷ b₆ ∷ b₇ ∷ b₈ ∷ bits) =
  cong (λ r → b₁ ∷ b₂ ∷ b₃ ∷ b₄ ∷ b₅ ∷ b₆ ∷ b₇ ∷ b₈ ∷ r) (concat-groupBytes n bits)

groupBytes-concat
  : ∀ {n} (v : Vec Byte n) → groupBytes n (Vec.concat (Vec.map byteToBits v)) ≡ v
groupBytes-concat []                                    = refl
groupBytes-concat (byte b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ ∷ v) =
  cong (byte b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ ∷_) (groupBytes-concat v)

fromBits-toBits : ∀ bs → fromBits (length bs) (toBits bs) ≡ bs
fromBits-toBits bs =
  trans (cong (λ v → fromVec (reverseVec v))
              (groupBytes-concat (reverseVec (toVec bs))))
        (trans (cong fromVec (reverseVec-involutive (toVec bs))) (fromVec-toVec bs))

length-fromBits : ∀ n bits → length (fromBits n bits) ≡ n
length-fromBits n bits = length-fromVec (reverseVec (groupBytes n bits))
```

`onBits` preserves the length, is the identity when the bit operation is, and composes.

```
length-onBits : ∀ (f : ∀ {n} → Bits n → Bits n) bs → length (onBits f bs) ≡ length bs
length-onBits f bs = length-fromBits (length bs) (f (toBits bs))

onBits-id
  : ∀ (f : ∀ {n} → Bits n → Bits n) bs → f (toBits bs) ≡ toBits bs → onBits f bs ≡ bs
onBits-id f bs eq = trans (cong (fromBits (length bs)) eq) (fromBits-toBits bs)

onBits-fromVec
  : ∀ (f : ∀ {n} → Bits n → Bits n) {n} (v : Vec Byte n)
  → onBits f (fromVec v)
  ≡ fromBits n (f (Vec.concat (Vec.map byteToBits (reverseVec v))))
onBits-fromVec f v = cong G (toVec-fromVec v)
  where
    G : Σ ℕ (Vec Byte) → ByteString
    G (k , w) = fromBits k (f (Vec.concat (Vec.map byteToBits (reverseVec w))))

onBits-∘
  : ∀ (f g : ∀ {n} → Bits n → Bits n) bs
  → onBits f (onBits g bs) ≡ onBits (λ v → f (g v)) bs
onBits-∘ f g bs =
  trans (onBits-fromVec f (reverseVec (groupBytes n x)))
        (cong (λ v → fromBits n (f v))
              (trans (cong (λ w → Vec.concat (Vec.map byteToBits w))
                           (reverseVec-involutive (groupBytes n x)))
                     (concat-groupBytes n x)))
  where
    n = length bs
    x = g (toBits bs)
```

### Bits by Position

`bitAt bs i` is the bit `bᵢ`, or `false` if `i` is out of range. It lets us state the
equations that define shifts and rotations with natural numbers as positions.

```
bitAt : ∀ {n} → Bits n → ℕ → Bool
bitAt []       _       = false
bitAt (b ∷ _)  zero    = b
bitAt (_ ∷ bs) (suc i) = bitAt bs i

bitAt-lookup : ∀ {n} (bs : Bits n) i → bitAt bs (Fin.toℕ i) ≡ Vec.lookup bs i
bitAt-lookup (_ ∷ _)  Fin.zero    = refl
bitAt-lookup (_ ∷ bs) (Fin.suc i) = bitAt-lookup bs i
```

Two vectors with the same bits are equal.

```
bitAt-ext
  : ∀ {n} (bs cs : Bits n) → (∀ i → i < n → bitAt bs i ≡ bitAt cs i) → bs ≡ cs
bitAt-ext []       []       _  = refl
bitAt-ext (_ ∷ bs) (_ ∷ cs) eq =
  cong₂ _∷_ (eq 0 (s≤s z≤n)) (bitAt-ext bs cs λ i i<n → eq (suc i) (s≤s i<n))
```

How `bitAt` interacts with the operations used to define shifts and rotations:

```
bitAt-≥ : ∀ {n} (bs : Bits n) {i} → n ≤ i → bitAt bs i ≡ false
bitAt-≥ []       _         = refl
bitAt-≥ (_ ∷ bs) (s≤s n≤i) = bitAt-≥ bs n≤i

bitAt-replicate : ∀ n i → bitAt (Vec.replicate n false) i ≡ false
bitAt-replicate zero    _       = refl
bitAt-replicate (suc _) zero    = refl
bitAt-replicate (suc n) (suc i) = bitAt-replicate n i

bitAt-padTo : ∀ {m k} (bs : Bits k) {i} → i < m → bitAt (padTo m bs) i ≡ bitAt bs i
bitAt-padTo []       {zero}  (s≤s _)   = refl
bitAt-padTo []       {suc i} (s≤s i<m) = bitAt-padTo [] i<m
bitAt-padTo (_ ∷ _)  {zero}  (s≤s _)   = refl
bitAt-padTo (_ ∷ bs) {suc i} (s≤s i<m) = bitAt-padTo bs i<m

bitAt-dropBits : ∀ {n} k (bs : Bits n) i → bitAt (dropBits k bs) i ≡ bitAt bs (k + i)
bitAt-dropBits zero    _        _ = refl
bitAt-dropBits (suc _) []       _ = refl
bitAt-dropBits (suc k) (_ ∷ bs) i = bitAt-dropBits k bs i

bitAt-++-<
  : ∀ {m n} (bs : Bits m) (cs : Bits n) {i} → i < m
  → bitAt (bs Vec.++ cs) i ≡ bitAt bs i
bitAt-++-< (_ ∷ _)  _  {zero}  _         = refl
bitAt-++-< (_ ∷ bs) cs {suc _} (s≤s i<m) = bitAt-++-< bs cs i<m

bitAt-++-≥
  : ∀ {m n} (bs : Bits m) (cs : Bits n) {i} → m ≤ i
  → bitAt (bs Vec.++ cs) i ≡ bitAt cs (i ∸ m)
bitAt-++-≥ []       _  _         = refl
bitAt-++-≥ (_ ∷ bs) cs (s≤s m≤i) = bitAt-++-≥ bs cs m≤i

padTo-id : ∀ {n} (bs : Bits n) → padTo n bs ≡ bs
padTo-id []       = refl
padTo-id (b ∷ bs) = cong (b ∷_) (padTo-id bs)
```

### Shifts

The defining equations of shifts. For a left shift, `dᵢ = bᵢ₋ₖ` if `k ≤ i`, and `dᵢ = 𝟶`
otherwise. For a right shift, `dᵢ = bᵢ₊ₖ`, which is 𝟶 if `i + k` is out of range.

```
shiftLeft-≥
  : ∀ {n} k (bs : Bits n) {i} → i < n → k ≤ i → bitAt (shiftLeft k bs) i ≡ bitAt bs (i ∸ k)
shiftLeft-≥ k bs i<n k≤i =
  trans (bitAt-padTo (Vec.replicate k false Vec.++ bs) i<n)
        (bitAt-++-≥ (Vec.replicate k false) bs k≤i)

shiftLeft-<
  : ∀ {n} k (bs : Bits n) {i} → i < n → i < k → bitAt (shiftLeft k bs) i ≡ false
shiftLeft-< k bs {i} i<n i<k = begin
  bitAt (shiftLeft k bs) i   ≡⟨ bitAt-padTo (zeros Vec.++ bs) i<n ⟩
  bitAt (zeros Vec.++ bs) i  ≡⟨ bitAt-++-< zeros bs i<k ⟩
  bitAt zeros i              ≡⟨ bitAt-replicate k i ⟩
  false                      ∎
  where
    open ≡-Reasoning
    zeros = Vec.replicate k false

shiftRight-bitAt
  : ∀ {n} k (bs : Bits n) {i} → i < n → bitAt (shiftRight k bs) i ≡ bitAt bs (i + k)
shiftRight-bitAt k bs {i} i<n = begin
  bitAt (shiftRight k bs) i  ≡⟨ bitAt-padTo (dropBits k bs) i<n ⟩
  bitAt (dropBits k bs) i    ≡⟨ bitAt-dropBits k bs i ⟩
  bitAt bs (k + i)           ≡⟨ cong (bitAt bs) (ℕₚ.+-comm k i) ⟩
  bitAt bs (i + k)           ∎
  where open ≡-Reasoning
```

Shifting by zero is the identity.

```
shiftLeft-zero : ∀ {n} (bs : Bits n) → shiftLeft 0 bs ≡ bs
shiftLeft-zero = padTo-id

shiftRight-zero : ∀ {n} (bs : Bits n) → shiftRight 0 bs ≡ bs
shiftRight-zero = padTo-id
```

Shifting by at least the length clears every bit.

```
shiftLeft-overflow
  : ∀ {n} k (bs : Bits n) → n ≤ k → shiftLeft k bs ≡ Vec.replicate n false
shiftLeft-overflow {n} k bs n≤k = bitAt-ext _ _ λ i i<n →
  trans (shiftLeft-< k bs i<n (ℕₚ.<-≤-trans i<n n≤k))
        (sym (bitAt-replicate n i))

shiftRight-overflow
  : ∀ {n} k (bs : Bits n) → n ≤ k → shiftRight k bs ≡ Vec.replicate n false
shiftRight-overflow {n} k bs n≤k = bitAt-ext _ _ λ i i<n →
  trans (shiftRight-bitAt k bs i<n)
        (trans (bitAt-≥ bs (ℕₚ.≤-trans n≤k (ℕₚ.m≤n+m k i)))
               (sym (bitAt-replicate n i)))
```

### Rotations

The defining equation of a right rotation is `dᵢ = b₍ᵢ₊ₘ₎ mod n`. Let `r = m mod n`. The
first `n ∸ r` bits of the result come from the vector without its `r` lowest bits, and there
`i + r < n`. The remaining ones start again from `b₀`, and there `i + r` exceeds `n` by
exactly the distance from the start.

```
private
  %-addˡ : ∀ x b N .{{_ : ℕ.NonZero N}} → (x % N + b) % N ≡ (x + b) % N
  %-addˡ x b N = begin
    (x % N + b) % N          ≡⟨ %-distribˡ-+ (x % N) b N ⟩
    (x % N % N + b % N) % N  ≡⟨ cong (λ y → (y + b % N) % N) (m%n%n≡m%n x N) ⟩
    (x % N + b % N) % N      ≡⟨ %-distribˡ-+ x b N ⟨
    (x + b) % N              ∎
    where open ≡-Reasoning

  %-addʳ : ∀ x b N .{{_ : ℕ.NonZero N}} → (x + b % N) % N ≡ (x + b) % N
  %-addʳ x b N = begin
    (x + b % N) % N  ≡⟨ cong (_% N) (ℕₚ.+-comm x (b % N)) ⟩
    (b % N + x) % N  ≡⟨ %-addˡ b x N ⟩
    (b + x) % N      ≡⟨ cong (_% N) (ℕₚ.+-comm b x) ⟩
    (x + b) % N      ∎
    where open ≡-Reasoning

  -- Rotating right by `N ∸ k % N` and then by `k` is a full turn.
  sub-mod : ∀ k n → (suc n ∸ k % suc n + k) % suc n ≡ 0
  sub-mod k n = begin
    (N ∸ k % N + k) % N      ≡⟨ %-addʳ (N ∸ k % N) k N ⟨
    (N ∸ k % N + k % N) % N  ≡⟨ cong (_% N) (ℕₚ.m∸n+n≡m (ℕₚ.<⇒≤ (m%n<n k N))) ⟩
    N % N                    ≡⟨ n%n≡0 N ⟩
    0                        ∎
    where
      open ≡-Reasoning
      N = suc n

rotateRight-bitAt
  : ∀ {n} m (bs : Bits (suc n)) {i} → i < suc n
  → bitAt (rotateRight m bs) i ≡ bitAt bs ((i + m) % suc n)
rotateRight-bitAt {n} m bs {i} i<N =
  trans (bitAt-padTo (dropBits r bs Vec.++ bs) i<N)
        (trans (split (i ℕ.<? N ∸ r)) (cong (bitAt bs) (%-addʳ i m N)))
  where
    open ≡-Reasoning
    N = suc n
    r = m % N

    r≤N : r ≤ N
    r≤N = ℕₚ.<⇒≤ (m%n<n m N)

    split : Dec (i < N ∸ r) → bitAt (dropBits r bs Vec.++ bs) i ≡ bitAt bs ((i + r) % N)
    split (yes i<N∸r) = begin
      bitAt (dropBits r bs Vec.++ bs) i  ≡⟨ bitAt-++-< (dropBits r bs) bs i<N∸r ⟩
      bitAt (dropBits r bs) i            ≡⟨ bitAt-dropBits r bs i ⟩
      bitAt bs (r + i)                   ≡⟨ cong (bitAt bs) (ℕₚ.+-comm r i) ⟩
      bitAt bs (i + r)                   ≡⟨ cong (bitAt bs) (m<n⇒m%n≡m i+r<N) ⟨
      bitAt bs ((i + r) % N)             ∎
      where
        i+r<N : i + r < N
        i+r<N = subst (i + r <_) (ℕₚ.m∸n+n≡m r≤N) (ℕₚ.+-monoˡ-< r i<N∸r)
    split (no i≮N∸r) = begin
      bitAt (dropBits r bs Vec.++ bs) i  ≡⟨ bitAt-++-≥ (dropBits r bs) bs N∸r≤i ⟩
      bitAt bs j                         ≡⟨ cong (bitAt bs) (m<n⇒m%n≡m j<N) ⟨
      bitAt bs (j % N)                   ≡⟨ cong (bitAt bs) ([m+n]%n≡m%n j N) ⟨
      bitAt bs ((j + N) % N)             ≡⟨ cong (λ x → bitAt bs (x % N)) j+N≡i+r ⟩
      bitAt bs ((i + r) % N)             ∎
      where
        j = i ∸ (N ∸ r)

        N∸r≤i : N ∸ r ≤ i
        N∸r≤i = ℕₚ.≮⇒≥ i≮N∸r

        j<N : j < N
        j<N = ℕₚ.≤-<-trans (ℕₚ.m∸n≤m i (N ∸ r)) i<N

        j+N≡i+r : j + N ≡ i + r
        j+N≡i+r = begin
          j + N              ≡⟨ cong (j +_) (ℕₚ.m∸n+n≡m r≤N) ⟨
          j + (N ∸ r + r)    ≡⟨ +-assoc j (N ∸ r) r ⟨
          j + (N ∸ r) + r    ≡⟨ cong (_+ r) (ℕₚ.m∸n+n≡m N∸r≤i) ⟩
          i + r              ∎
```

Rotations by `a` and then `b` compose to a rotation by `a + b`, and rotating by a multiple
of the length is the identity. Both follow from modular arithmetic on the positions.

```
rotateRight-rotateRight
  : ∀ {n} a b (bs : Bits n) → rotateRight a (rotateRight b bs) ≡ rotateRight (a + b) bs
rotateRight-rotateRight {zero}  a b bs = refl
rotateRight-rotateRight {suc n} a b bs = bitAt-ext _ _ λ i i<N → begin
  bitAt (rotateRight a (rotateRight b bs)) i  ≡⟨ rotateRight-bitAt a (rotateRight b bs) i<N ⟩
  bitAt (rotateRight b bs) ((i + a) % N)      ≡⟨ rotateRight-bitAt b bs (m%n<n (i + a) N) ⟩
  bitAt bs (((i + a) % N + b) % N)            ≡⟨ cong (bitAt bs) (%-addˡ (i + a) b N) ⟩
  bitAt bs ((i + a + b) % N)                  ≡⟨ cong (λ x → bitAt bs (x % N)) (+-assoc i a b) ⟩
  bitAt bs ((i + (a + b)) % N)                ≡⟨ rotateRight-bitAt (a + b) bs i<N ⟨
  bitAt (rotateRight (a + b) bs) i            ∎
  where
    open ≡-Reasoning
    N = suc n

rotateRight-id : ∀ {n} a (bs : Bits (suc n)) → a % suc n ≡ 0 → rotateRight a bs ≡ bs
rotateRight-id {n} a bs a%N≡0 = bitAt-ext _ _ λ i i<N → begin
  bitAt (rotateRight a bs) i    ≡⟨ rotateRight-bitAt a bs i<N ⟩
  bitAt bs ((i + a) % N)        ≡⟨ cong (bitAt bs) (%-addʳ i a N) ⟨
  bitAt bs ((i + a % N) % N)    ≡⟨ cong (λ x → bitAt bs ((i + x) % N)) a%N≡0 ⟩
  bitAt bs ((i + 0) % N)        ≡⟨ cong (λ x → bitAt bs (x % N)) (+-identityʳ i) ⟩
  bitAt bs (i % N)              ≡⟨ cong (bitAt bs) (m<n⇒m%n≡m i<N) ⟩
  bitAt bs i                    ∎
  where
    open ≡-Reasoning
    N = suc n

rotateRight-zero : ∀ {n} (bs : Bits n) → rotateRight 0 bs ≡ bs
rotateRight-zero {zero}  bs = refl
rotateRight-zero {suc n} bs = rotateRight-id 0 bs refl

rotateLeft-zero : ∀ {n} (bs : Bits n) → rotateLeft 0 bs ≡ bs
rotateLeft-zero {zero}  bs = refl
rotateLeft-zero {suc n} bs = rotateRight-id (suc n) bs (n%n≡0 (suc n))
```

Left and right rotations by the same amount are mutually inverse.

```
rotateLeft-rotateRight : ∀ {n} k (bs : Bits n) → rotateLeft k (rotateRight k bs) ≡ bs
rotateLeft-rotateRight {zero}  k bs = refl
rotateLeft-rotateRight {suc n} k bs =
  trans (rotateRight-rotateRight (suc n ∸ k % suc n) k bs)
        (rotateRight-id (suc n ∸ k % suc n + k) bs (sub-mod k n))

rotateRight-rotateLeft : ∀ {n} k (bs : Bits n) → rotateRight k (rotateLeft k bs) ≡ bs
rotateRight-rotateLeft {zero}  k bs = refl
rotateRight-rotateLeft {suc n} k bs =
  trans (rotateRight-rotateRight k l bs)
        (rotateRight-id (k + l) bs (trans (cong (_% suc n) (ℕₚ.+-comm k l)) (sub-mod k n)))
  where
    l = suc n ∸ k % suc n
```

### Counting, Searching and Writing Bits

There are at most `n` set bits in a vector of length `n`.

```
popCount-≤ : ∀ {n} (bs : Bits n) → popCount bs ≤ n
popCount-≤ []           = z≤n
popCount-≤ (false ∷ bs) = ℕₚ.m≤n⇒m≤1+n (popCount-≤ bs)
popCount-≤ (true  ∷ bs) = s≤s (popCount-≤ bs)
```

`findFirstSet` returns the lowest set bit, or `nothing` if no bit is set.

```
findFirstSet-lookup
  : ∀ {n} (bs : Bits n) {i} → findFirstSet bs ≡ just i → Vec.lookup bs i ≡ true
findFirstSet-lookup (true  ∷ _)  refl = refl
findFirstSet-lookup (false ∷ bs) eq with findFirstSet bs in e
findFirstSet-lookup (false ∷ bs) refl | just _  = findFirstSet-lookup bs e
findFirstSet-lookup (false ∷ bs) ()   | nothing

findFirstSet-minimal
  : ∀ {n} (bs : Bits n) {i} → findFirstSet bs ≡ just i
  → ∀ j → j Fin.< i → Vec.lookup bs j ≡ false
findFirstSet-minimal (true  ∷ _)  refl j ()
findFirstSet-minimal (false ∷ bs) eq j j<i with findFirstSet bs in e
findFirstSet-minimal (false ∷ bs) refl Fin.zero    _   | just _ = refl
findFirstSet-minimal (false ∷ bs) refl (Fin.suc j) j<i | just _ =
  findFirstSet-minimal bs e j (ℕ.s<s⁻¹ j<i)
findFirstSet-minimal (false ∷ bs) () _ _ | nothing

findFirstSet-nothing
  : ∀ {n} (bs : Bits n) → findFirstSet bs ≡ nothing → ∀ i → Vec.lookup bs i ≡ false
findFirstSet-nothing (true  ∷ _)  () _
findFirstSet-nothing (false ∷ bs) eq i with findFirstSet bs in e
findFirstSet-nothing (false ∷ bs) () _           | just _
findFirstSet-nothing (false ∷ bs) _  Fin.zero    | nothing = refl
findFirstSet-nothing (false ∷ bs) _  (Fin.suc i) | nothing = findFirstSet-nothing bs e i
```

After `setBits is u`, the bits at the indices in `is` are `u` and all others are
unchanged.

```
lookup-setBits-∈
  : ∀ {n} {i : Fin n} is u (bs : Bits n) → i ∈ is → Vec.lookup (setBits is u bs) i ≡ u
lookup-setBits-∈ (j L.∷ is) u bs (here refl) = Vec.lookup∘update j (setBits is u bs) u
lookup-setBits-∈ {i = i} (j L.∷ is) u bs (there p) with j Fin.≟ i
... | yes refl = Vec.lookup∘update j (setBits is u bs) u
... | no j≢i   =
  trans (Vec.lookup∘update′ (λ i≡j → j≢i (sym i≡j)) (setBits is u bs) u)
        (lookup-setBits-∈ is u bs p)

lookup-setBits-∉
  : ∀ {n} {i : Fin n} is u (bs : Bits n) → i ∉ is
  → Vec.lookup (setBits is u bs) i ≡ Vec.lookup bs i
lookup-setBits-∉ L.[]       u bs _  = refl
lookup-setBits-∉ (j L.∷ is) u bs i∉ =
  trans (Vec.lookup∘update′ (λ i≡j → i∉ (here i≡j)) (setBits is u bs) u)
        (lookup-setBits-∉ is u bs (λ p → i∉ (there p)))
```

## Properties of the Bit-level Operations on ByteStrings

The laws for bit vectors carry over to ByteStrings through `onBits`.

### Shifts

Shifting by zero is the identity, and shifting by at least the length in bits clears every
bit. Both shifts and rotations preserve the length.

```
private
  reverse-replicate
    : ∀ {A : Set} n (x : A) → reverseVec (Vec.replicate n x) ≡ Vec.replicate n x
  reverse-replicate n x =
    trans (reverseVec-reverse w)
          (trans (cong Vec.reverse (sym (Vec.map-const w x)))
                 (trans (sym (Vec.map-reverse (const x) w))
                        (Vec.map-const (Vec.reverse w) x)))
    where w = Vec.replicate n x

  groupBytes-replicate
    : ∀ n → groupBytes n (Vec.replicate (n * 8) false) ≡ Vec.replicate n (fillByte false)
  groupBytes-replicate zero    = refl
  groupBytes-replicate (suc n) = cong (fillByte false ∷_) (groupBytes-replicate n)

  fromVec-replicate : ∀ n b → fromVec (Vec.replicate n b) ≡ replicate n b
  fromVec-replicate zero    b = refl
  fromVec-replicate (suc n) b = cong (b ∷_) (fromVec-replicate n b)

  fromBits-replicate
    : ∀ n → fromBits n (Vec.replicate (n * 8) false) ≡ replicate n (fillByte false)
  fromBits-replicate n =
    trans (cong (λ v → fromVec (reverseVec v)) (groupBytes-replicate n))
          (trans (cong fromVec (reverse-replicate n (fillByte false)))
                 (fromVec-replicate n (fillByte false)))

length-shift : ∀ bs k → length (shift bs k) ≡ length bs
length-shift bs (pos k)    = length-onBits (shiftLeft k) bs
length-shift bs -[1+ k ] = length-onBits (shiftRight (suc k)) bs

shift-zero : ∀ bs → shift bs (pos 0) ≡ bs
shift-zero bs = onBits-id (shiftLeft 0) bs (shiftLeft-zero (toBits bs))

shift-overflow
  : ∀ bs k → length bs * 8 ≤ ℤ.∣ k ∣
  → shift bs k ≡ replicate (length bs) (fillByte false)
shift-overflow bs (pos k) n≤k =
  trans (cong (fromBits (length bs)) (shiftLeft-overflow k (toBits bs) n≤k))
        (fromBits-replicate (length bs))
shift-overflow bs -[1+ k ] n≤k =
  trans (cong (fromBits (length bs)) (shiftRight-overflow (suc k) (toBits bs) n≤k))
        (fromBits-replicate (length bs))
```

### Rotations

Rotating by zero is the identity, and rotating by `k` and then by `- k` gets back the
input.

```
length-rotate : ∀ bs k → length (rotate bs k) ≡ length bs
length-rotate bs (pos k)    = length-onBits (rotateLeft k) bs
length-rotate bs -[1+ k ] = length-onBits (rotateRight (suc k)) bs

rotate-zero : ∀ bs → rotate bs (pos 0) ≡ bs
rotate-zero bs = onBits-id (rotateLeft 0) bs (rotateLeft-zero (toBits bs))

rotate-inverse : ∀ bs k → rotate (rotate bs k) (ℤ.- k) ≡ bs
rotate-inverse bs (pos zero) =
  trans (rotate-zero (rotate bs (pos 0))) (rotate-zero bs)
rotate-inverse bs (pos (suc k)) =
  trans (onBits-∘ (rotateRight (suc k)) (rotateLeft (suc k)) bs)
        (onBits-id (λ v → rotateRight (suc k) (rotateLeft (suc k) v)) bs
                   (rotateRight-rotateLeft (suc k) (toBits bs)))
rotate-inverse bs -[1+ k ] =
  trans (onBits-∘ (rotateLeft (suc k)) (rotateRight (suc k)) bs)
        (onBits-id (λ v → rotateLeft (suc k) (rotateRight (suc k) v)) bs
                   (rotateLeft-rotateRight (suc k) (toBits bs)))
```

### Counting and Searching

```
private
  popCount-zero : ∀ {n} (bs : Bits n) → (∀ i → Vec.lookup bs i ≡ false) → popCount bs ≡ 0
  popCount-zero []       _ = refl
  popCount-zero (b ∷ bs) h with b | h Fin.zero
  ... | false | _ = popCount-zero bs (λ i → h (Fin.suc i))
  ... | true  | ()

countBits-≤ : ∀ bs → countBits bs ℤ.≤ pos (length bs * 8)
countBits-≤ bs = ℤ.+≤+ (popCount-≤ (toBits bs))
```

`findFirstBit` returns `-1` only if no bit is set.

```
findFirstBit-none : ∀ bs → findFirstBit bs ≡ -[1+ 0 ] → countBits bs ≡ pos 0
findFirstBit-none bs eq with findFirstSet (toBits bs) in e
findFirstBit-none bs () | just _
findFirstBit-none bs _  | nothing =
  cong pos (popCount-zero (toBits bs) (findFirstSet-nothing (toBits bs) e))
```
