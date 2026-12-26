---
title: Untyped.Purity
layout: page
---

# Definitions of Purity for Terms
```
module Untyped.Purity where
```

## Imports

```
open import Untyped using (_⊢; case; builtin; _·_; force; `; ƛ; delay; con; constr; error)
open import Relation.Nullary using (Dec; yes; no; ¬_; _×-dec_)
open import Builtin using (Builtin; arity; arity₀)
open import RawU using (TmCon)
open import Data.Product using (_,_; _×_ ; ∃)
open import Data.Fin using (Fin; zero; suc)
open import Data.Nat using (ℕ; zero; suc; _>_; _>?_)
open import Data.Nat.Properties using (0≢1+n; suc-injective)
open import Data.List using (List; _∷_; [])
open import Data.List.Relation.Unary.All using (All; _∷_; []; map)
open import Data.Maybe using (just; nothing; from-just; Maybe)
open import Data.Maybe.Properties using (just-injective)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Nullary.Negation using (contradiction)
open import Relation.Binary.PropositionalEquality.Core using (trans; _≢_; subst; sym; cong)
open import Data.Empty using (⊥; ⊥-elim)
open import Function.Base using (case_of_; _∘_)
open import Untyped.CEK using (lookup?)
open import VerifiedCompilation.UntypedViews
open import Untyped.Reduction
open import Builtin using (signature)
open import Builtin.Signature using (args♯; fv)

private variable
  n m m' n' i nf na : ℕ
  M N L V : n ⊢
  Ms Ns Ls : List (n ⊢)
  c : TmCon
  b : Builtin
```
## Saturation

This formalises the compiler's purity analysis, which finds terms that are
guaranteed to terminate at run-time.

A term `M` is `Pure` if it is of one of several syntactic forms. For example, a
lambda `ƛ N` is pure because it is a value. If `M` is pure, then so is `force
(delay M)`, because it will do one extra reduction. A variable `` ` x `` is also
pure, because a variable can only be a value at run-time.

A term `M` is `PBApp M nf na` when it is a built-in application (forced or
applied to `Pure` terms), that still expects `nf` forces and `na` pure
arguments. Note that this differs from `PBApp` in `Semantics.Value`, which
requires `Value` arguments.

```
data Pure : (n ⊢) → Set
data PBApp : n ⊢ → (forces : ℕ) → (args : ℕ) → Set

data Pure where
    force-delay :
        Pure M
     →  ----------------------
        Pure (force (delay M))

    β-redex :
        Pure M
     →  Pure N
     →  ----------------
        Pure ((ƛ M) · N)

    constr :
        (i : ℕ)
     →  All Pure Ms
     →  ------------------
        Pure (constr i Ms)

    bApp-force :
        PBApp (force M) nf (suc na)
     →  --------------------------
        Pure (force M)

    bApp-· :
        PBApp (M · N) nf (suc na)
     →  ------------------------
        Pure (M · N)

    bApp-builtin :
        PBApp (builtin {n = n} b) nf (suc na)
     →  ------------------------------
        Pure (builtin {n = n} b)


    ` :
        (v : Fin n)
     →  -----------
        Pure (` v)

    delay :
        (M : n ⊢)
     →  --------------
        Pure (delay M)

    ƛ :
        (M : suc n ⊢)
     →  ----------
        Pure (ƛ M)

    con :
        (c : TmCon)
     →  --------------------
        Pure {n = n} (con c)

data PBApp where
  builtin :
      (b : Builtin)
   →  -------------------------------------------------------------
      PBApp (builtin {n} b) (fv (signature b)) (args♯ (signature b))

  force :
      PBApp M (suc nf) (suc na)
   →  --------------------------
      PBApp (force M) nf (suc na)

  _·_ :
      PBApp M zero (suc (suc na))
   →  Pure N
   →  ---------------------------
      PBApp (M · N) zero (suc na)
```

## Basic properties

`PBApp`'s term argument determines the amount of expected forces and
applications.

```
PBApp-determines₁ : PBApp M m n → PBApp M m' n' → m ≡ m'
PBApp-determines₁ (builtin b) (builtin b₁) = refl
PBApp-determines₁ (force B) (force B') = suc-injective (PBApp-determines₁ B B')
PBApp-determines₁ (B · M) (B' · N) = PBApp-determines₁ B B'

PBApp-determines₂ : PBApp M m n → PBApp M m' n' → n ≡ n'
PBApp-determines₂ (builtin b) (builtin b₁) = refl
PBApp-determines₂ (force B) (force B') = PBApp-determines₂ B B'
PBApp-determines₂ (B · x) (B' · x₁) = suc-injective (PBApp-determines₂ B B')
```

## Decision procedures

```
isPure? : (M : n ⊢) → Dec (Pure M)
isPBApp? : (M : n ⊢) → Dec (∃ λ m → ∃ λ n → PBApp M m (suc n))
allPure? : (Ms : List (n ⊢)) → Dec (All Pure Ms)

isPure? (` x) = yes (` x)
isPure? (ƛ M) = yes (ƛ M)
isPure? (delay M) = yes (delay M)
isPure? (con c) = yes (con c)
isPure? (constr i Ms)
  with allPure? Ms
... | yes PMs = yes (constr i PMs)
... | no ¬PMs = no λ { (constr i PMs) → ¬PMs PMs }
isPure? (case M Ms) = no λ ()
isPure? error = no λ ()
isPure? (builtin b) = yes (bApp-builtin (builtin b))


isPure? L@(M · N)
  with isPBApp? L | (ƛ? ⋯) M
... | yes (_ , _ , BL) | _ = yes (bApp-· BL)
... | no ¬BL | no ¬ƛ = no λ { (β-redex _ _) → ¬ƛ (ƛ! (match! _))
                            ; (bApp-· BL) → ¬BL (_ , _ , BL) }
... | no ¬BL | yes (ƛ! (match! M'))
  with isPure? M' ×-dec isPure? N
... | yes (PM' , PN) = yes (β-redex PM' PN)
... | no ¬PM',N      = no λ { (β-redex PM' PN) → ¬PM',N (PM' , PN)
                            ; (bApp-· BL) → ¬BL (_ , _ , BL) }

isPure? L@(force M)
  with isPBApp? L | (delay? ⋯) M
... | yes (_ , _ , BL) | _ = yes (bApp-force BL)
... | no ¬BL | no ¬delayM = no λ { (force-delay PM') → ¬delayM (delay! (match! _))
                                 ; (bApp-force BL) → ¬BL (_ , _ , BL) }
... | no ¬BL | yes (delay! (match! M'))
  with isPure? M'
... | yes PM' = yes (force-delay PM')
... | no ¬PM' = no λ { (force-delay PM') → ¬PM' PM'
                     ; (bApp-force BL) → ¬BL (_ , _ , BL) }

allPure? [] = yes []
allPure? (M ∷ Ms)
  with isPure? M ×-dec allPure? Ms
... | yes (PM , PMs) = yes (PM ∷ PMs)
... | no ¬PM,PMs = no λ { (PM ∷ PMs) → ¬PM,PMs (PM , PMs) }


isPBApp? (M · N)
  with isPBApp? M ×-dec isPure? N
... | yes ((0 , (suc n) , BM) , PN) = yes (_ , _ , BM · PN)
... | yes ((suc n , _ , BM) , PN) = no λ { (_ , _ , (BM' · _)) → 0≢1+n (PBApp-determines₁ BM' BM) }
... | yes ((_ , 0 , BM) , PN) = no λ { (_ , _ , (BM' · _)) → 0≢1+n (suc-injective (PBApp-determines₂ BM BM'))}
... | no ¬BM×PN = no λ { (_ , _ , (BM · N)) → ¬BM×PN ((_ , _ , BM) , N) }
isPBApp? (force M)
  with isPBApp? M
... | yes (suc n , _ , BM) = yes (_ , _ , force BM)
... | yes (0 , _ , BM) = no λ { (_ , _ , force BM') → 0≢1+n (PBApp-determines₁ BM BM') }
... | no ¬BM = no λ { (_ , _ , force BM) → ¬BM (_ , _ , BM) }
isPBApp? (builtin b) = yes (_ , _ , builtin b)
isPBApp? (` x) = no λ ()
isPBApp? (ƛ M) = no λ ()
isPBApp? (delay M) = no λ ()
isPBApp? (con x) = no λ ()
isPBApp? (constr i xs) = no λ ()
isPBApp? (case M ts) = no λ ()
isPBApp? error = no λ ()
```
