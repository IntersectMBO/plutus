---
title: Untyped.Purity.Soundness
layout: page
---
```
module Untyped.Purity.Soundness where

open import Untyped.Purity
```

## Soundness of `Pure`

Proves that `Pure` is sound with respect to reduction semantics. I.e. a `Pure`
term should have a terminating sequence of reduction steps (generalised to
closing substitutions for open terms)

```
open import Data.Nat using (ℕ; suc; zero)
open import Data.Fin using (Fin; suc; zero)
open import Data.List using (List)
open import Data.List.Relation.Unary.All using (All; _∷_; []; map)
open import Data.Product using (_,_; _×_ ; ∃)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; _≢_; subst; sym; cong)

open import Builtin
open import Builtin.Signature using (args♯; fv)
open import Untyped
open import Untyped.Reduction
open import Untyped.RenamingSubstitution using (sub)
open import Untyped.CEK using (env2sub)
open import Untyped.Semantics.Value using (Value; BApp)
open Value
open BApp
open import Untyped.Reduction using (_⟶_; _-*→_)
open import Untyped.RenamingSubstitution
open _⟶_
open _-*→_

private variable
  n m i nf na : ℕ
  M N L V : n ⊢
  Ms Ns Ls : List (n ⊢)
  c : TmCon
  b : Builtin

variable
  σ : Sub m n
```

## Closing substitutions

We consider closing substitutions: substitutions that map variables to closed
values.

```
record Subᵥ (σ : Sub n 0) : Set where
  constructor
    terminates
  field
    run : (v : Fin n) → Value (σ v)

open Subᵥ
```

```
extendᵥ : Subᵥ σ → Value M → Subᵥ (extend σ M)
run (extendᵥ σᵥ VM) zero = VM
run (extendᵥ σᵥ VM) (suc v) = run σᵥ v
```

## Open extension of terminating predicate

We extend the termination relation `↓` to open terms with closing substitutions.
A term must terminate after closing it with an arbitrary substitution.

```
record _↓ᴼ (M : n ⊢) : Set where
  constructor terminates
  field
    run : ∀ {σ} → Subᵥ σ → sub σ M ↓

open _↓ᴼ
```

A corresponding extension for `↓b`.

```
record _↓bᴼ (M : n ⊢) (n : ℕ) (m : ℕ): Set where
  constructor
    terminates
  field
    runᵇ : ∀ {σ} → Subᵥ σ → (sub σ M ↓b) n m

open _↓bᴼ
```

The open extension of built-in termination implies normal termination (any
partially applied built-in is also a value).

```
↓bᴼ-↓ᴼ : (M ↓bᴼ) n (suc m) → M ↓ᴼ
run (↓bᴼ-↓ᴼ M↓bᴼ) σᵥ
  with runᵇ M↓bᴼ σᵥ
... | terminatesᵇ BN M-*→N = terminates (bApp BN) M-*→N
```


## Preservation lemmas

Each of the rules of `Pure` preserves `↓ᴼ`.

```
force-delay-↓ᴼ :
    M ↓ᴼ
 →  ------------------
    force (delay M) ↓ᴼ
run (force-delay-↓ᴼ M↓) vσ = β-force ∷↓ run M↓ vσ

β-↓ᴼ :
     M ↓ᴼ
  →  N ↓ᴼ
  → ------------
    (ƛ M · N) ↓ᴼ
run (β-↓ᴼ {M = M} M↓ N↓) {σ = σ} Vσ
  with run N↓ Vσ
... | terminates {V = V} VV σN-*→
  with run M↓ (extendᵥ Vσ VV)
... | terminates VW σ'M-*→
  rewrite sym (sub-extend σ M V)
  = terminates VW (β-ƛ* VV σN-*→ σ'M-*→)


`-↓ᴼ :
    (x : Fin n)
 →  -------------
    (` x) ↓ᴼ
run (`-↓ᴼ x) vσ = terminates (run vσ x) []

ƛ-↓ᴼ :
    ---------
    (ƛ M) ↓ᴼ
run ƛ-↓ᴼ vσ = terminates (ƛ _) []

delay-↓ᴼ :
    -------------
    delay M ↓ᴼ
run delay-↓ᴼ vσ = terminates (delay _) []

con-↓ᴼ :
    -------------
    con {n = n} c ↓ᴼ
run con-↓ᴼ vσ = terminates (con _) []
```

Preservation across constructors requires an additional lemma.

```
constr↓constr :
    Value V
 →  constr i Ms -*→ V
 →  ------------------------
    ∃ λ Vs → V ≡ constr i Vs
constr↓constr v [] = _ , refl
constr↓constr v (ξ-constr-here x ∷ L-*→V)
  with constr↓constr v L-*→V
... | _ , refl = _ , refl
constr↓constr v (ξ-constr-there _ _ ∷ L-*→V)
  with constr↓constr v L-*→V
... | _ , refl = _ , refl
constr↓constr (bApp ()) (E-constr-here ∷ [])
constr↓constr (bApp ()) (E-constr-there _ _ ∷ [])


constr-↓ᴼ :
    All _↓ᴼ Ms
 →  --------------
    constr i Ms ↓ᴼ
run (constr-↓ᴼ []) vσ = terminates (constr _ _ []) []
run (constr-↓ᴼ {i = i} (M↓ ∷ Ms↓)) vσ
  with run M↓ vσ | run (constr-↓ᴼ {i = i} Ms↓) vσ
...  | terminates V σM-*→  | terminates W constr-*→
  with constr↓constr W constr-*→ | W
... | _ , refl | constr _ _ Vs = terminates
                                   (constr _ _ (V ∷ Vs))
                                   (-*→-trans (ξ-constr-here* σM-*→) (ξ-constr-there* V constr-*→))
```

All rules of `PBApp` preserve `↓bᴼ`.

```
builtin-↓ᴼ :
    (b : Builtin)
 →  --------------------------------------------------------------
    ((builtin {n} b) ↓bᴼ) (fv (signature b)) (args♯ (signature b))
runᵇ (builtin-↓ᴼ b) σᵥ = terminatesᵇ (builtin b) []

force-↓ᴼ :
     (M ↓bᴼ) (suc n) (suc m)
  →  --------------------------
     (force M ↓bᴼ) n (suc m)
runᵇ (force-↓ᴼ M↓bᴼ) σᵥ
  with runᵇ M↓bᴼ σᵥ
... | terminatesᵇ BN σM-*→N = terminatesᵇ (force BN) (ξ-force* σM-*→N)

·-↓ᴼ :
    (M ↓bᴼ) zero (suc (suc m))
 →  N ↓ᴼ
 →  -----------------------
    ((M · N) ↓bᴼ) zero (suc m)
runᵇ (·-↓ᴼ M↓bᴼ N↓ᴼ) σᵥ
  with runᵇ M↓bᴼ σᵥ | run N↓ᴼ σᵥ
... | terminatesᵇ BM σM-*→ | terminates VN σN-*→ = terminatesᵇ (BM · VN) (-*→-trans (ξ-·₁* σM-*→) (ξ-·₂* (bApp BM) σN-*→))
```

## Soundness

The soundness proof is by induction using the preservation lemmas.

```
Pure-↓ᴼ  : Pure M → M ↓ᴼ
PBApp-↓ᴼ : PBApp M n (suc m) → (M ↓bᴼ) n (suc m)
Pure-↓ᴼ* : All Pure Ms → All _↓ᴼ Ms

Pure-↓ᴼ (force-delay PM) = force-delay-↓ᴼ (Pure-↓ᴼ PM)
Pure-↓ᴼ (β-redex PM PN)  = β-↓ᴼ (Pure-↓ᴼ PM) (Pure-↓ᴼ PN)
Pure-↓ᴼ (` v)            = `-↓ᴼ v
Pure-↓ᴼ (constr i PMs)   = constr-↓ᴼ (Pure-↓ᴼ* PMs)
Pure-↓ᴼ (bApp-force b)   = ↓bᴼ-↓ᴼ (PBApp-↓ᴼ b)
Pure-↓ᴼ (bApp-· b)       = ↓bᴼ-↓ᴼ (PBApp-↓ᴼ b)
Pure-↓ᴼ (bApp-builtin b) = ↓bᴼ-↓ᴼ (PBApp-↓ᴼ b)
Pure-↓ᴼ (delay M)        = delay-↓ᴼ
Pure-↓ᴼ (ƛ M)            = ƛ-↓ᴼ
Pure-↓ᴼ (con c)          = con-↓ᴼ

PBApp-↓ᴼ (builtin b) = builtin-↓ᴼ b
PBApp-↓ᴼ (force M) = force-↓ᴼ (PBApp-↓ᴼ M)
PBApp-↓ᴼ (M · N) = ·-↓ᴼ (PBApp-↓ᴼ M) (Pure-↓ᴼ N)

Pure-↓ᴼ* [] = []
Pure-↓ᴼ* (PM ∷ PMs) = Pure-↓ᴼ PM ∷ Pure-↓ᴼ* PMs
```
