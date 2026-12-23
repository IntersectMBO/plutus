---
title: Untyped Reductions
layout: page
---

```
module Untyped.Reduction where
```

## Imports

```
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _,_; ∃; ∃-syntax; _×_)
open import Data.Nat using (ℕ; zero; suc)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; _∷_; [])
open import Data.List.Relation.Binary.Pointwise using (Pointwise; _∷_; [])
open import Relation.Binary.PropositionalEquality as Eq using (_≡_; refl)

open import Builtin using (Builtin)
open import Untyped using (_⊢; iterApp)
open _⊢
open import Untyped.RenamingSubstitution using (_[_])
open import Untyped.CEK using (lookup?)
open import Untyped.Semantics.Value
open import RawU using (TmCon)
```

## Fixity and variables

```
infix 5 _⟶_

private variable
  n m i : ℕ
  M N L O V W : n ⊢
  M' N' V' : n ⊢
  Ms Ns Vs : List (n ⊢)
  Ms' : List (n ⊢)
  b : Builtin
  c : TmCon
```

## Small-step reduction
```
-- FIXME: This can use the function from CEK but
-- it will require building the correct BApp type...
postulate
  reduceBuiltin : n ⊢ → n ⊢

-- TODO: the pdf spec has a rule for a built-in application that doesn't make
-- progress. It will be removed (then remove this comment)
-- (https://github.com/IntersectMBO/plutus-private/issues/2439)

-- TODO: add casing on constants

data _⟶_ : 0 ⊢ → 0 ⊢ → Set where

  -- Reduction rules (reductions)

  β-ƛ :
      Value V
   →  -----------------
      ƛ M · V ⟶ M [ V ]

  β-builtin :
      BApp (M · N) zero zero
   →  -------------------------------
      M · N ⟶ reduceBuiltin (M · N)

  β-force :

      -------------------
      force (delay M) ⟶ M

  β-case :
      All Value Vs
   →  lookup? i Ms ≡ just M
   →  ------------------------------------
      case (constr i Vs) Ms ⟶ iterApp M Vs


  -- Reduction rules (propagation)

  ξ-·₁ :
      M ⟶ M'
   →  --------------
      M · N ⟶ M' · N

  ξ-·₂ :
      Value V
   →  M ⟶ M'
   →  --------------
      V · M ⟶ V · M'

  ξ-force :
      M ⟶ M'
   →  ------------------
      force M ⟶ force M'

  ξ-case :
      M ⟶ M'
   →  ----------------------
      case M Ms ⟶ case M' Ms

  ξ-constr-here :
      M ⟶ M'
   →  --------------------------------------
      constr i (M ∷ Ms) ⟶ constr i (M' ∷ Ms)

  ξ-constr-there :
      Value V
   →  constr i Ms ⟶ constr i Ms'
   →  -------------------------------------
      constr i (V ∷ Ms) ⟶ constr i (V ∷ Ms')


  -- Error rules


  -- Structural errors
  E-case :
      lookup? i Ns ≡ nothing
   →  -----------------------------
      case (constr i Ms) Ns ⟶ error

  E-force-ƛ :
      -------------------
      force (ƛ M) ⟶ error

  E-force-con :

      ---------------------
      force (con c) ⟶ error

  E-force-constr :
      ---------------------------
      force (constr i Ms) ⟶ error

  E-force-builtin :
      BApp M zero (suc n)
   →  -------------------
      force M ⟶ error

  E-·-builtin :
      BApp M (suc m) n
   →  ----------------------
      M · N ⟶ error

  E-·-con :

      -------------------
      con c · M ⟶ error

  E-·-delay :
      ---------------------
      delay M · N ⟶ error

  E-·-constr :
      All Value Vs               -- See Note [Value conditions for determinism]
   →  -------------------------
      constr i Vs · N ⟶ error

  E-case-ƛ :

      ---------------------
      case (ƛ M) Ms ⟶ error

  E-case-delay :

      -------------------------
      case (delay M) Ms ⟶ error

  E-case-con :

      -----------------------
      case (con c) Ms ⟶ error

  E-case-builtin :
      BApp M m (suc n)
   →  ----------------------
      case M Ms ⟶ error



  -- error rules (propagation)

  E-·₁ :
      -----------------
      error · N ⟶ error

  E-·₂ :
      Value V                   -- See Note [Value conditions for determinism]
   →  -----------------
      V · error ⟶ error

  E-force :
      -------------------
      force error ⟶ error

  E-constr-here :
      -----------------------------
      constr i (error ∷ Ms) ⟶ error

  E-constr-there :
      Value V                   -- See Note [Value conditions for determinism]
   →  constr i Ms ⟶ error
   →  -------------------------
      constr i (V ∷ Ms) ⟶ error

  E-case-error :

      ---------------------
      case error Ms ⟶ error
```

Note [Value conditions for determinism]

In rules like `E-·₂` there is a condition `Value V` which is necessary.
Otherwise determinism does not hold, and e.g. `M · error` could step in two
different ways.


## Multi-step relation

A term can take zero or more steps.

```
infix 5 _-*→_
infixr 5 _∷_

data _-*→_ : 0 ⊢ → 0 ⊢ → Set where
  [] :
      ------
      M -*→ M

  _∷_ :
      M ⟶ L
   →  L -*→ N
      ------
   →  M -*→ N
```

The multi-step relation is transitive.

```
-*→-trans :
    M -*→ L
 →  L -*→ N
    ------
 →  M -*→ N
-*→-trans [] M→*N = M→*N
-*→-trans (M→L ∷ L→*N) [] = M→L ∷ L→*N
-*→-trans (M→Q ∷ Q→*L) (L→R ∷ R→*N) = M→Q ∷ (-*→-trans Q→*L (L→R ∷ R→*N))
```

Single-step rules admit a multi-step version. By convention, this is the rule
name suffixed with a *.

```
β-ƛ* :
    Value V
 →  N -*→ V
 →  M [ V ] -*→ W
 →  --------------
    (ƛ M) · N -*→ W
β-ƛ* VV [] M[V]-*→
  = β-ƛ VV
  ∷ M[V]-*→
β-ƛ* VV (N⟶L ∷ L-*→V) M[V]-*→
  = ξ-·₂ (ƛ _) N⟶L
  ∷ β-ƛ* VV L-*→V M[V]-*→

ξ-constr-here* :
    M -*→ N
 →  ---------------------------------------
    constr i (M ∷ Ms) -*→ constr i (N ∷ Ms)
ξ-constr-here* [] = []
ξ-constr-here* (M⟶L ∷ L-*→N) = ξ-constr-here M⟶L ∷ ξ-constr-here* L-*→N

constr-*→constr :
   constr i Ms ⟶ L
   → L -*→ constr i Ns
   → ∃ λ Ls → L ≡ constr i Ls
constr-*→constr step@(ξ-constr-here _) _ = _ , refl
constr-*→constr (ξ-constr-there x step) steps = _ , refl
constr-*→constr E-constr-here (() ∷ steps)
constr-*→constr (E-constr-there x step) (() ∷ steps)

ξ-constr-there* :
    Value V
 →  constr i Ms -*→ constr i Ns
 →  --------------------------------------
    constr i (V ∷ Ms) -*→ constr i (V ∷ Ns)
ξ-constr-there* v [] = []
ξ-constr-there* v (constr⟶ ∷ constr-*→)
  with constr-*→constr constr⟶ constr-*→
... | Ls , refl
  with ξ-constr-there* v constr-*→
... | steps = ξ-constr-there v constr⟶ ∷ steps


ξ-force* :
    M -*→ N
 →  -------------------
    force M -*→ force N
ξ-force* [] = []
ξ-force* (M→L ∷ L-*→N) = ξ-force M→L ∷ ξ-force* L-*→N

ξ-·₁* :
    M -*→ N
 →  ----------------
    M · L -*→ N · L
ξ-·₁* [] = []
ξ-·₁* (M⟶M' ∷ M-*→N) = ξ-·₁ M⟶M' ∷ ξ-·₁* M-*→N

ξ-·₂* :
      Value V
   →  M -*→ N
   →  ---------------
      V · M -*→ V · N
ξ-·₂* VV [] = []
ξ-·₂* VV (M⟶L ∷ L-*→N) = ξ-·₂ VV M⟶L ∷ ξ-·₂* VV L-*→N
```


## Termination

A term is terminating if it can take a sequence of steps to a `Value`.

```
data _↓ : 0 ⊢ → Set where
  terminates :
      Value V
   →  M -*→ V
   →  ------
      M ↓

_∷↓_ : M ⟶ N → N ↓ → M ↓
M⟶N ∷↓ terminates VL N-*→L = terminates VL (M⟶N ∷ N-*→L)
```

A term is BApp-terminating if it can take a sequence of steps to an unsaturated
`BApp`.

```
data _↓b : (n ⊢) → ℕ → ℕ → Set where
  terminatesᵇ :
      BApp N n (suc m)
   →  M -*→ N
   →  ----------------
      (M ↓b) n (suc m)
```
