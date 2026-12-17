---
title: Untyped.Semantics.Value
layout: page
---

```
module Untyped.Semantics.Value where

```

This module describes which untyped Plutus Core terms are *values*, meaning terms that
are fully evaluated.

## Imports

```
open import Untyped
open import Data.Nat using (ℕ; zero; suc)
open import Data.Nat.Properties using (suc-injective; 0≢1+n; 1+n≢0)
open import Data.List using (List; _∷_; [])
open import Data.List.Relation.Unary.All using (All)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (Dec; yes; no; ¬_; _×-dec_; map′)
open import Builtin
open import Builtin.Signature using (args♯; fv)

```

## Preliminaries

```
private variable
  m n m' n' nf na : ℕ
  M N L : n ⊢

```

## Values

`Value` and `BApp` are mutually defined: a builtin application takes values as
arguments, and some builtin applications are themselves values. `BApp` describes builtin
applications, saturated or not; `Value` picks out the unsaturated ones.

```
data BApp : n ⊢ → (forces : ℕ) → (args : ℕ) → Set

```

Constants are already results; `delay`s and `ƛ`s are values because their bodies aren't
evaluated yet. A `constr` is a value when all its fields are. A builtin is only evaluated
once it has all of its forces and arguments, so a builtin application is a value while it
still expects an argument (`suc na`). Since forces come before arguments (see below) and
every builtin takes at least one argument, this excludes exactly the saturated
applications.

```
data Value : n ⊢ → Set where
  con : (t : TmCon) → Value {n} (con t)
  delay : (t : n ⊢) → Value (delay t)
  ƛ : (t : suc n ⊢) → Value (ƛ t)
  constr : (i : ℕ) (ts : List (n ⊢)) → All Value ts → Value (constr i ts)
  bApp : BApp M nf (suc na) → Value M

-- bApp-force :
--   BApp (force M) nf (suc na)
--   →
--     Value (force M)
-- bApp-·     : BApp (M · N) nf (suc na) → Value (M · N)

```

## Builtin applications

`BApp M nf na` says that `M` is a builtin applied to some forces and arguments,
and that it still expects `nf` more forces and `na` more term arguments.

**Convention: all forces come before any argument.** A builtin must receive every one of
its forces before its first term argument, so `force` requires non-zero `na` and `_·_`
requires `nf` to be `zero`.

```
data BApp  where
  builtin
    : (b : Builtin)
    → BApp (builtin {n} b) (fv (signature b)) (args♯ (signature b))
  force
    : BApp M (suc nf) (suc na)
    → BApp (force M) nf (suc na)
  _·_
    : BApp M zero (suc na)
    → Value N
    → BApp (M · N) zero na

β : BApp M nf na → Builtin
β (builtin b) = b
β (force M)   = β M
β (M · _)     = β M

```

## A built-in application determines its nat indices

```
BApp-determines₁ : BApp M m n → BApp M m' n' → m ≡ m'
BApp-determines₁ (builtin _) (builtin _) = refl
BApp-determines₁ (force B) (force B') = suc-injective (BApp-determines₁ B B')
BApp-determines₁ (_ · _) (_ · _) = refl

BApp-determines₂ : BApp M m n → BApp M m' n' → n ≡ n'
BApp-determines₂ (builtin _) (builtin _) = refl
BApp-determines₂ (force B) (force B') = BApp-determines₂ B B'
BApp-determines₂ (B · _) (B' · _) = suc-injective (BApp-determines₂ B B')
```

## Decision procedures

```
open import VerifiedCompilation.UntypedViews
open import Data.Product using (_,_; ∃)
open import Data.List.Relation.Unary.All using (_∷_; [])

isValue : (M : n ⊢) → Dec (Value M)
isValue* : (Ms : List (n ⊢)) → Dec (All Value Ms)
isBApp : (M : n ⊢) → Dec (∃ λ m → ∃ λ n → BApp M m n)

isValue (ƛ M) = yes (ƛ M)
isValue M@(L · N)
  with (isBApp (L · N))
... | no ¬m,n,B = no λ { (bApp B) → ¬m,n,B (_ , _ , B) }
... | yes (m , (suc n) , B) = yes (bApp B)
... | yes (_ , zero , (B · _)) =
  no λ { (bApp (B' · _)) → 0≢1+n (suc-injective (BApp-determines₂ B B')) }
isValue M@(force N)
  with isBApp (force N)
... | yes (_ , suc n , B) = yes (bApp B)
... | yes (_ , zero , B) = no λ { (bApp B') → 0≢1+n (BApp-determines₂ B B') }
... | no ¬m,n,B = no λ { (bApp B) → ¬m,n,B (_ , _ , B) }
isValue (delay M) = yes (delay M)
isValue (con x) = yes (con x)
isValue (constr i Ms)
  with isValue* Ms
... | yes VMs = yes (constr i Ms VMs)
... | no ¬VMs = no λ { (constr i ts VMs) → ¬VMs VMs }

isValue (` x) = no λ { (bApp ()) }
isValue (case M Ms) = no λ { (bApp ()) }
isValue (builtin b) = yes (bApp (builtin b))
isValue error = no λ { (bApp ()) }

isValue* [] = yes []
isValue* (M ∷ Ms)
  with isValue M ×-dec isValue* Ms
... | yes (VM , VMs) = yes (VM ∷ VMs)
... | no ¬VM-VMs = no λ { (VM ∷ VMs) → ¬VM-VMs (VM , VMs) }


isBApp (M · N)
  with isBApp M | isValue N
... | yes (0     , suc n , B) | yes VN = yes (_ , _ , B · VN)
... | yes (0     , suc n , B) | no ¬VN = no λ { (fst , fst₁ , (B' · VN)) → ¬VN VN }
... | yes (suc m , suc n , B) | _      = no λ { (_ , _ , (B' · _)) → 1+n≢0 (BApp-determines₁ B B') }
... | yes (0     , 0     , B) | _      = no λ { (_ , _ , (B' · _)) → 0≢1+n (BApp-determines₂ B B') }
... | no ¬m,n,B               | VN     = no λ { (m , n , (B · VN)) → ¬m,n,B (_ , _ , B) }
isBApp (force M)
  with isBApp M
... | yes (suc n , suc m , B) = yes (_ , _ , force B)
... | yes (zero  , _     , B) = no λ { (fst , fst₁ , force B') → 0≢1+n (BApp-determines₁ B B') }
... | no ¬m,n,B               = no λ { (_ , _ , force B) → ¬m,n,B (_ , _ , B) }
isBApp (builtin b) = yes (_ , _ , builtin b)
isBApp (` x) = no λ ()
isBApp (ƛ M) = no λ ()
isBApp (delay M) = no λ ()
isBApp (con x) = no λ ()
isBApp (constr i xs) = no λ ()
isBApp (case M ts) = no λ ()
isBApp error = no λ ()
```
