---
title: Utils
layout: page
---
```
module Utils where
```
## Imports
```
open import Relation.Binary.PropositionalEquality using (_≡_;refl;cong;sym;trans;cong₂;subst)
open import Function using (const;_∘_)
open import Data.Nat using (ℕ;zero;suc;_≤‴_;_≤_;_+_;_<_;_<?_)
open import Data.Fin using (Fin;suc;zero;toℕ;fromℕ<)
open _≤_
open _≤‴_
open import Data.Nat.Properties
               using (+-suc;m+1+n≢m;+-cancelˡ-≡;m≢1+n+m;m+1+n≢0;+-cancelʳ-≡;+-assoc;+-comm;+-identityʳ)
open import Relation.Binary using (Decidable)
import Data.Integer as I
import Data.List as L
open import Data.Sum using (_⊎_;inj₁;inj₂)
open import Relation.Nullary using (Dec;yes;no;¬_;isYes)
open import Data.Empty using (⊥;⊥-elim)
open import Data.Integer using (ℤ; +_)
open import Data.String using (String)
open import Data.Bool using (Bool; true; false; _∧_)
open import Data.Maybe using (Maybe; just; nothing; maybe)
                           renaming (_>>=_ to mbind) public
open import Data.Unit using (⊤)
open import Level using (_⊔_)

open import Builtin.ByteString.Base using (ByteString)
import Builtin.ByteString.Base as BS
open import Builtin.Array.Base using (Array)

{-# FOREIGN GHC import Raw #-}

```
## Either

We cannot use the standard library's Either as it is not set up to
compile the Haskell's Either and compile pragmas have to go in the
same module as definitions.
```

data Either (A B : Set) : Set where
  inj₁ : A → Either A B
  inj₂ : B → Either A B

{-# COMPILE GHC Either = data Either (Left | Right) #-}

either : {A B C : Set} → Either A B → (A → C) → (B → C) → C
either (inj₁ a) f g = f a
either (inj₂ b) f g = g b

is-inj₁ : ∀ {A B} → Either A B → Bool
is-inj₁ (inj₁ _) = false
is-inj₁ (inj₂ _) = true

is-inj₂ : ∀ {A B} → Either A B → Bool
is-inj₂ (inj₂ _) = true
is-inj₂ (inj₁ _) = false

eitherBind : ∀{A B E} → Either E A → (A → Either E B) → Either E B
eitherBind (inj₁ e) f = inj₁ e
eitherBind (inj₂ a) f = f a

decIf : ∀{A B : Set} → Dec A → B → B → B
decIf (yes p) t f = t
decIf (no ¬p) t f = f

infixr 8 _<|>_

_<|>_ : ∀{A : Set} → Maybe A → Maybe A → Maybe A
nothing <|> m = m
just x <|> _ = just x

maybeToEither : {A B : Set} → A → Maybe B → Either A B
maybeToEither x = maybe inj₂ (inj₁ x)

-- try = flip maybeToEither
try : {A B : Set} → Maybe B → A → Either A B
try m x = maybe inj₂ (inj₁ x) m

eitherToMaybe : ∀ {A B} → Either A B → Maybe B
eitherToMaybe (inj₁ _) = nothing
eitherToMaybe (inj₂ x) = just x

natToFin : {n : ℕ} → ℕ → Maybe (Fin n)
natToFin {n} m with m <? n
... | yes n<m = just (fromℕ< n<m)
... | no _ = nothing

intToFin : {n : ℕ} → ℤ → Maybe (Fin n)
intToFin (+ m)      = natToFin m
intToFin I.-[1+ _ ] = nothing

cong₃ : {A B C D : Set} → (f : A → B → C → D)
  → {a a' : A} → a ≡ a'
  → {b b' : B} → b ≡ b'
  → {c c' : C} → c ≡ c'
  → f a b c ≡ f a' b' c'
cong₃ f refl refl refl = refl

≡-subst-removable : ∀ {a p} {A : Set a}
                    (P : A → Set p) {x y} (p q : x ≡ y) z →
                    subst P p z ≡ subst P q z
≡-subst-removable P refl refl z = refl
 ```
## Natural Sum Type

The type `n ∔ n' ≡ m` takes two naturals `n` and `n'` such that they sum to m.
It is helpful when one wants to do `m` things, while keeping track
of the number of done things (`n`) and things to do (`n'`).
```

data _∔_≣_ : ℕ → ℕ → ℕ → Set where
  start : (n : ℕ) →  0 ∔ n ≣ n
  bubble : ∀{n n' m : ℕ} → n ∔ suc n' ≣ m → suc n ∔ n' ≣ m

unique∔ : ∀{n n' m : ℕ}(p p' : n ∔ n' ≣ m) → p ≡ p'
unique∔ (start _) (start _) = refl
unique∔ (bubble p) (bubble p') = cong bubble (unique∔ p p')


+2∔ : ∀(n m t : ℕ) → n + m ≡ t → n ∔ m ≣ t
+2∔ zero m .(zero + m) refl = start _
+2∔ (suc n) m t p = bubble (+2∔ n (suc m) t (trans (+-suc n m) p))

∔2+ : ∀{n m t : ℕ} → n ∔ m ≣ t  → n + m ≡ t
∔2+ (start _) = refl
∔2+ (bubble bt) = trans (sym (+-suc _ _)) (∔2+ bt)

alldone : ∀(n : ℕ) → n ∔ zero ≣ n
alldone n = +2∔ n 0 n (+-identityʳ n)

```
## Monads

This introduces the Monad operators.

```
record Monad (F : Set → Set) : Set₁ where
  field
    return : ∀{A} → A → F A
    _>>=_   : ∀{A B} → F A → (A → F B) → F B

  _>>_ : ∀{A B} → F A → F B → F B
  as >> bs = as >>= const bs

  fmap : ∀{A B} → (A → B) → F A → F B
  fmap f as = as >>= (return ∘ f)

open Monad {{...}} public

instance
  MaybeMonad : Monad Maybe
  MaybeMonad = record { return = just ; _>>=_ = mbind }

sumBind : {A B C : Set} → A ⊎ C → (A → B ⊎ C) → B ⊎ C
sumBind (inj₁ a) f = f a
sumBind (inj₂ c) f = inj₂ c

SumMonad : (C : Set) → Monad (_⊎ C)
SumMonad A = record { return = inj₁ ; _>>=_ = sumBind }

EitherMonad : (E : Set) → Monad (Either E)
EitherMonad E = record { return = inj₂ ; _>>=_ = eitherBind }

-- one instance to rule them all...
instance
  EitherP : {A : Set} → Monad (Either A)
  Monad.return EitherP = inj₂
  Monad._>>=_ EitherP  = eitherBind

withE : {A B C : Set} → (A → B) → Either A C → Either B C
withE f (inj₁ a) = inj₁ (f a)
withE f (inj₂ c) = inj₂ c

dec2Either : {A : Set} → Dec A → Either (¬ A) A
dec2Either (yes p) = inj₂ p
dec2Either (no ¬p) = inj₁ ¬p

```
# Writer Monad
```

record Writer (M : Set)(A : Set) : Set where
   constructor _,_
   field
     wrvalue : A
     accum : M

module WriterMonad {M : Set}(e : M)(_∙_ : M → M → M) where
  instance
    WriterMonad : Monad (Writer M)
    Monad.return WriterMonad x = x , e
    (WriterMonad Monad.>>= (x , w)) f = let (y , w') = f x in y , (w ∙ w')

  tell : (w : M) → Writer M ⊤
  tell w = _ , w

```
## Errors

```
data RuntimeError : Set where
  gasError : RuntimeError
  userError : RuntimeError
  runtimeTypeError : RuntimeError

{-# COMPILE GHC RuntimeError = data RuntimeError (GasError | UserError | RuntimeTypeError) #-}
```
## Record Types
```

record _×_ (A B : Set) : Set where
    constructor _,_
    field
      proj₁ : A
      proj₂ : B

infixr 4 _,_
infixr 2 _×_

{-# FOREIGN GHC type Pair a b = (a , b) #-}
{-# COMPILE GHC _×_ = data Pair ((,))  #-}

```
## Lists and Maps
```

data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A

data All {l}  {A : Set} (P : A → Set l) : List A → Set l where
  []  : All P []
  _∷_ : ∀ {x xs} (px : P x) (pxs : All P xs) → All P (x ∷ xs)

length : ∀ {A} → List A → ℕ
length [] = 0
length (x ∷ xs) = suc (length xs)

map : ∀{A B} → (A → B) → List A → List B
map f [] = []
map f (x ∷ xs) = f x ∷ map f xs

toList : ∀{A} →  List A → L.List A
toList [] = L.[]
toList (x ∷ xs) = x L.∷ toList xs

fromList : ∀{A} →  L.List A → List A
fromList L.[] = []
fromList (x L.∷ xs) = x ∷ fromList xs

-- Implementation of UPLC's dropList builtin
dropLIST : ∀{A} → ℤ → List A → List A
dropLIST (+ n) l = drop n l
  where drop : ∀{A} → ℕ → List A → List A
        drop zero xs = xs
        drop (suc n) [] = []
        drop (suc n) (_ ∷ xs) = drop n xs
dropLIST _ l = l

map-cong : ∀{A B : Set}{xs : L.List A}{f g : A → B}
     → (∀ x → f x ≡ g x)
     → L.map f xs ≡ L.map g xs
map-cong {xs = L.[]} p = refl
map-cong {xs = x L.∷ xs} p = cong₂ L._∷_ (p x) (map-cong p)

infixr 5 _∷_

sequence : ∀ {A M} {{_ : Monad M}} → List (M A) → M (List A)
sequence [] = return []
sequence (mx ∷ mxs) =
    mx >>= λ x →
    sequence mxs >>= λ xs →
    return (x ∷ xs)

mapM : ∀ {A B M} {{_ : Monad M}} → (A → M B) → List A → M (List B)
mapM f = sequence ∘ map f

{-# COMPILE GHC List = data [] ([] | (:)) #-}

```
## Arrays

Arrays are defined in `Builtin.Array.Base`, as lists of the standard library. Array
literals in certificates and in the conformance tests are written with the lists defined
above, and converted by `mkArray`.

```
mkArray : {A : Set} → List A → Array A
mkArray = toList
```
## DATA
```

data DATA : Set where
  ConstrDATA :  I.ℤ → List DATA → DATA
  MapDATA : List (DATA × DATA) → DATA
  ListDATA : List DATA → DATA
  iDATA : I.ℤ → DATA
  bDATA : ByteString → DATA

{-# FOREIGN GHC import qualified FFI.Constant as C #-}
{-# COMPILE GHC DATA = data C.DATA (C.ConstrDATA
                                  | C.MapDATA
                                  | C.ListDATA
                                  | C.IDATA
                                  | C.BDATA) #-}

eqDATA : DATA → DATA → Bool
eqListDATA : List DATA → List DATA → Bool
eqListPairDATA : List (DATA × DATA) → List (DATA × DATA) → Bool

eqDATA (ConstrDATA i₁ l₁) (ConstrDATA i₂ l₂) = isYes (i₁ I.≟ i₂) ∧ eqListDATA l₁ l₂
eqDATA (MapDATA m₁)       (MapDATA m₂)       = eqListPairDATA m₁ m₂
eqDATA (ListDATA l₁)      (ListDATA l₂)      = eqListDATA l₁ l₂
eqDATA (iDATA i₁)         (iDATA i₂)         = isYes (i₁ I.≟ i₂)
eqDATA (bDATA b₁)         (bDATA b₂)         = isYes (b₁ BS.≟ b₂)
eqDATA _                  _                  = false

eqListDATA []        []        = true
eqListDATA (x₁ ∷ l₁) (x₂ ∷ l₂) = eqDATA x₁ x₂ ∧ eqListDATA l₁ l₂
eqListDATA _         _         = false

eqListPairDATA []               []               = true
eqListPairDATA ((x₁ , y₁) ∷ m₁) ((x₂ , y₂) ∷ m₂) =
  eqDATA x₁ x₂ ∧ eqDATA y₁ y₂ ∧ eqListPairDATA m₁ m₂
eqListPairDATA _                _                = false
{-# COMPILE GHC eqDATA as agdaEqDATA #-}
```

Lists and maps of different lengths are not equal, even if one is a prefix of the other,
and different ByteStrings are not equal:

```
private
  _ : eqDATA (ListDATA (iDATA (+ 0) ∷ [])) (ListDATA []) ≡ false
  _ = refl

  _ : eqDATA (ConstrDATA (+ 0) (iDATA (+ 1) ∷ []))
             (ConstrDATA (+ 0) (iDATA (+ 1) ∷ iDATA (+ 2) ∷ [])) ≡ false
  _ = refl

  _ : eqDATA (MapDATA ((iDATA (+ 0) , iDATA (+ 1)) ∷ [])) (MapDATA []) ≡ false
  _ = refl

  _ : eqDATA (bDATA (BS.mkByteString "00")) (bDATA (BS.mkByteString "01")) ≡ false
  _ = refl

  _ : eqDATA (MapDATA ((iDATA (+ 0) , bDATA (BS.mkByteString "ff")) ∷ []))
             (MapDATA ((iDATA (+ 0) , bDATA (BS.mkByteString "ff")) ∷ [])) ≡ true
  _ = refl
```

```
postulate Bls12-381-G1-Element : Set
{-# FOREIGN GHC import qualified PlutusCore.Crypto.BLS12_381.G1 as G1 #-}
{-# COMPILE GHC Bls12-381-G1-Element = type G1.Element #-}

-- Agda implementation should only be used as part of deciding builtin equality.
-- See "Decidable Equality of Builtins" in "VerifiedCompilation.Equality".
eqBls12-381-G1-Element : Bls12-381-G1-Element → Bls12-381-G1-Element → Bool
eqBls12-381-G1-Element _ _ = Bool.true
{-# COMPILE GHC eqBls12-381-G1-Element = (==) #-}

postulate Bls12-381-G2-Element : Set
{-# FOREIGN GHC import qualified PlutusCore.Crypto.BLS12_381.G2 as G2 #-}
{-# COMPILE GHC Bls12-381-G2-Element = type G2.Element #-}

-- Agda implementation should only be used as part of deciding builtin equality.
-- See "Decidable Equality of Builtins" in "VerifiedCompilation.Equality".
eqBls12-381-G2-Element : Bls12-381-G2-Element → Bls12-381-G2-Element → Bool
eqBls12-381-G2-Element _ _ = Bool.true
{-# COMPILE GHC eqBls12-381-G2-Element = (==) #-}

postulate Bls12-381-MlResult : Set
{-# FOREIGN GHC import qualified PlutusCore.Crypto.BLS12_381.Pairing as Pairing #-}
{-# COMPILE GHC Bls12-381-MlResult = type Pairing.MlResult #-}

-- Agda implementation should only be used as part of deciding builtin equality.
-- See "Decidable Equality of Builtins" in "VerifiedCompilation.Equality".
eqBls12-381-MlResult : Bls12-381-MlResult → Bls12-381-MlResult → Bool
eqBls12-381-MlResult _ _ = Bool.true
{-# COMPILE GHC eqBls12-381-MlResult = (==) #-}
```

## Value

The Value type is currently postulated, but should eventually be implemented,
for example as nested maps. 

```
-- FIXME (https://github.com/IntersectMBO/plutus-private/issues/1872)
postulate Value : Set
{-# FOREIGN GHC import qualified PlutusCore.Value as V #-}
{-# COMPILE GHC Value = type V.Value #-}
```

```
-- Agda implementation should only be used as part of deciding builtin equality.
-- See "Decidable Equality of Builtins" in "Untyped.Equality".
eqValue : Value → Value → Bool
eqValue _ _ = Bool.true
{-# COMPILE GHC eqValue = (==) #-}
```

### Constructing constants of type Value

Since the Value type is postulated, we also postulate a way to construct Value
constants, which is used for printing Value constants when dumping certifier
traces in Haskell (AgdaUnparse).

```
postulate valueFromList : List (ByteString × List (ByteString × ℤ)) → Value
```

An Agda implementation of Value should only have quantities in the interval
-2^127 ... 2^127-1, and must have ordered keys and no duplicated keys (see UPLC
specification pdf for more detail). Therefore, a function like `valueFromList`
would be partial in practice. For the time being, we keep the postulate as a
total function for convenience and because we expect the Haskell code to enforce
these constraints already.

## Kinds

The kind of types is `*`. Plutus core core is based on System Fω which
is higher order so we have `⇒` for type level functions. We also have
a kind called `#` which is used for builtin types.

```
data Kind : Set where
  *   : Kind               -- type
  ♯   : Kind               -- builtin
  _⇒_ : Kind → Kind → Kind -- function kind

{-# COMPILE GHC Kind = data KIND (Star | Sharp | Arrow )         #-}
```

Let `I`, `J`, `K` range over kinds:
```
variable
  I J K : Kind
```

## Strings

The `TRACE` builtin function is expected to produce the side effect of printing a string to a logging mechanism.
We do not formalize the effect here, since it is up to each node implementation to decide how to handle logging.
Instead, from the point of view of the semantics of UPLC, `TRACE` is a no-op.

```
TRACE : {a : Set} → String → a → a
TRACE _ x = x
```
