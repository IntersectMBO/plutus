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
open import Data.Nat.Properties using (0≢1+n)
open import Data.List using (List; _∷_; [])
open import Data.List.Relation.Unary.All using (All; _∷_; [])
open import Data.Maybe using (just; nothing; from-just)
open import Data.Maybe.Properties using (just-injective)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Nullary.Negation using (contradiction)
open import Relation.Binary.PropositionalEquality.Core using (trans; _≢_; subst; sym; cong)
open import Data.Empty using (⊥)
open import Function.Base using (case_of_; _∘_)
open import Untyped.CEK using (lookup?)
open import VerifiedCompilation.UntypedViews
open import Untyped.Reduction using (_⟶*_)
open import Builtin using (signature)
open import Builtin.Signature using (args♯; fv)

private variable
  n m i nf na : ℕ
  M N V : n ⊢
  Ms : List (n ⊢)
  c : TmCon
  b : Builtin
```
## Saturation

A term `M` is in `BApp M nf na` when it is built-in application (forced or
applied to `Pure` terms), that still expects `nf` forces and `na` pure
arguments. Note that this differs from `BApp` in `Semantics.Value`, which
requires `Value` arguments.

```
data Pure : (n ⊢) → Set
data BApp : n ⊢ → (forces : ℕ) → (args : ℕ) → Set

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
        BApp (force M) nf (suc na)
     →  --------------------------
        Pure (force M)

    bApp-· :
        BApp (M · N) nf (suc na)
     →  ------------------------
        Pure (M · N)

    bApp-builtin :
        BApp (builtin {n = n} b) nf na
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

data BApp where
  builtin :
      (b : Builtin)
   →  -------------------------------------------------------------
      BApp (builtin {n} b) (fv (signature b)) (args♯ (signature b))

  force :
      BApp M (suc nf) (suc na)
   →  --------------------------
      BApp (force M) nf (suc na)

  _·_ :
      BApp M zero (suc na)
   →  Pure N
   →  --------------------
      BApp (M · N) zero na

isPure? : (M : n ⊢) → Dec (Pure M)
isBApp? : (M : n ⊢) → Dec (∃ λ m → ∃ λ n → BApp M m (suc n))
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


isPure? _ = {! !}
allPure? = {! !}
isBApp? = {! !}

-- isPure? (force M)
--   with (delay? ⋯) M
-- isPure? .(force (delay N)) | yes (delay! (match! N))
--   with (isPure? N)
-- ... | yes PN = yes (force-delay PN)
-- ... | no ¬PN = no λ { (force-delay PN) → ¬PN PN
--                     ; (bApp-force (force ())) }
-- isPure? (force M) | no ¬delay
--   with isBApp? M
-- ... | yes (suc _ , _ , BM) = yes (bApp-force (force BM))
-- ... | yes (zero , _ , BM) = no {! !}
-- ... | no ¬BM = no λ { (force-delay _) → ¬delay (delay! (match! _))
--                     ; (bApp-force (force BM)) → ¬BM (_ , _ , BM) }
-- 
-- isPure? (M · N)
--   with (ƛ? ⋯) M
-- isPure? (.(ƛ L) · N) | yes (ƛ! (match! L))
--   with isPure? L ×-dec isPure? N
-- ... | yes (PL , PN) = yes (β-redex PL PN)
-- ... | no ¬PL = no λ { (β-redex PL PN) → ¬PL (PL , PN)
--                     ; (bApp-· (() · _)) }
-- isPure? (M · N) | no ¬ƛ
--   with isBApp? M ×-dec isPure? N
-- ... | yes ((0 , suc n , BM) , PN) = yes (bApp-· (BM · PN))
-- ... | yes ((_ , zero , BM) , PN) = {! !}
-- ... | no ¬BM·N = no λ { (β-redex x x₁) → ¬ƛ (ƛ! (match! _))
--                       ; (bApp-· BM·N) → {! !} }
-- 
-- allPure? [] = yes []
-- allPure? (t ∷ ts) with (isPure? t) ×-dec (allPure? ts)
-- ... | yes (p , ps) = yes (p ∷ ps)
-- ... | no ¬p = no λ { (px ∷ x) → ¬p (px , x) }
-- 
-- isBApp? (M · N)
--   with isBApp? M ×-dec isPure? N
-- ... | yes ((0 , (suc n) , BM) , PN) = yes (_ , _ , BM · PN)
-- ... | no ¬BM×PN = {! !}
-- isBApp? (force M)
--   with isBApp? M
-- ... | yes (_ , _ , BM) = yes {! !}
-- ... | no ¬BM = {! !}
-- isBApp? (builtin b) = yes (_ , _ , builtin b)
-- isBApp? (` x) = no λ ()
-- isBApp? (ƛ M) = no λ ()
-- isBApp? (delay M) = no λ ()
-- isBApp? (con x) = no λ ()
-- isBApp? (constr i xs) = no λ ()
-- isBApp? (case M ts) = no λ ()
-- isBApp? error = no λ ()
```

## Soundness of `Pure`

An open term is "pure" when closing it with an arbitrary value substitution
(TODO: could be a closing one-hole context) terminates with a value.

```
open import Untyped.RenamingSubstitution using (sub)
open import Untyped.CEK using (env2sub)
open import Untyped.Semantics.Value using (Value)
open import Untyped.Reduction using (_⟶_; _⟶*_)
open import Untyped.RenamingSubstitution
open _⟶_
open _⟶*_

data _⇓ : 0 ⊢ → Set where
  terminates :
      Value V
   →  M ⟶* V
   →  ------
      M ⇓

_⨾₀_ : (M ⟶ N) → (N ⇓) → (M ⇓)
M⟶N ⨾₀ terminates VL N⟶*L = terminates VL (M⟶N ⨾ N⟶*L)

variable
  σ : Sub m n

data Sub⇓ : Sub m 0 → Set where
  terminates :
      ((v : Fin n) → σ v ⇓)
   →  ---------------------
      Sub⇓ σ

extend-Sub⇓ : Sub⇓ σ → M ⇓ → Sub⇓ (extend σ M)
extend-Sub⇓ (terminates v→σv⇓) M⇓ =
  terminates λ { zero → M⇓
               ; (suc v) → v→σv⇓ v }

Sub⇓-extend :
    M ⇓
 →  Sub⇓ σ
 →  -------------------
    Sub⇓ (extend σ M)
Sub⇓-extend M⇓ (terminates v→⇓)
  = terminates λ { zero → M⇓
                 ; (suc v) → v→⇓ v }


data _⇓ₙ : n ⊢ → Set where
  terminates :
      (∀ {σ} → Sub⇓ σ → sub σ M ⇓)
   →  ----------------------------
      M ⇓ₙ



β-⇓ :
     M ⇓ₙ
  →  N ⇓
  → ---------
    (ƛ M · N) ⇓
β-⇓ = {! !}

--    sub (singleton N) (sub (lifts σ) M)
--  ≡ sub (sub (singleton N) ∘ lifts σ) M
--  ≡ sub (extend σ N) M

singleton : 0 ⊢ → Sub 1 0
singleton M = λ { zero → M }

∘-extend : sub (sub (singleton M) ∘ lifts σ) N ≡ sub (extend σ M) N
∘-extend = {! !}

Pure-⇓ₙ : Pure M → M ⇓ₙ
Pure-⇓ₙ (force-delay PM)
  with Pure-⇓ₙ PM
... | terminates σ→⇓ = terminates λ { goodσ → β-force ⨾₀ σ→⇓ goodσ }

Pure-⇓ₙ (β-redex PM PN)
  with Pure-⇓ₙ PM | Pure-⇓ₙ PN
... | terminates σ→M⇓ | terminates σ→N⇓
  = terminates λ { goodσ →
                     let goodσ' : Sub⇓ _
                         goodσ' = extend-Sub⇓ goodσ (σ→N⇓ goodσ)
                         -- Use good' like this:
                         --
                         --   σ→M⇓ goodσ' : sub ... M ⇓
                         --
                         -- TODO
                         -- The goodσ' approach doesn't seem to require
                         -- the β-⇓ lemma. That lemma just felt natural to prove
                         -- but perhaps it makes things harder?
                     in β-⇓ (terminates λ { x → {! !} }) (σ→N⇓ goodσ) }

Pure-⇓ₙ (constr i x) = {! !}
Pure-⇓ₙ (bApp-force x) = {! !}
Pure-⇓ₙ (bApp-· x) = {! !}
Pure-⇓ₙ (bApp-builtin x) = {! !}
Pure-⇓ₙ (` v) = {! !}
Pure-⇓ₙ (delay M) = {! !}
Pure-⇓ₙ (ƛ M) = {! !}
Pure-⇓ₙ (con c) = {! !}




--------------- OPEN TERMS --------------------------

data _⟶*ᵥ : n ⊢ → Set where
  reduce :
      (∀ ρ → sub (env2sub ρ) M ⟶* V)
   →  Value V
   →  ---------
      M ⟶*ᵥ

-- postulate
--   Pure-pure : ∀ {n} {M : n ⊢} → Pure M → M ⟶*ᵥ
```
