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
infix 5 _—→_

private variable
  n m i : ℕ
  M N L O V W B : n ⊢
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

data _—→_ : 0 ⊢ → 0 ⊢ → Set where

  -- Reduction rules (reductions)

  β-ƛ :
      Value V
   →  -----------------
      ƛ M · V —→ M [ V ]

  β-builtin :
      BApp (M · N) zero zero
   →  -------------------------------
      M · N —→ reduceBuiltin (M · N)

  β-force :

      -------------------
      force (delay M) —→ M

  β-case :
      All Value Vs
   →  lookup? i Ms ≡ just M
   →  ------------------------------------
      case (constr i Vs) Ms —→ iterApp M Vs


  -- Reduction rules (propagation)

  ξ-·₁ :
      M —→ M'
   →  --------------
      M · N —→ M' · N

  ξ-·₂ :
      Value V
   →  M —→ M'
   →  --------------
      V · M —→ V · M'

  ξ-force :
      M —→ M'
   →  ------------------
      force M —→ force M'

  ξ-case :
      M —→ M'
   →  ----------------------
      case M Ms —→ case M' Ms

  ξ-constr-here :
      M —→ M'
   →  --------------------------------------
      constr i (M ∷ Ms) —→ constr i (M' ∷ Ms)

  ξ-constr-there :
      Value V
   →  constr i Ms —→ constr i Ms'
   →  -------------------------------------
      constr i (V ∷ Ms) —→ constr i (V ∷ Ms')


  -- Error rules


  -- Structural errors
  E-case :
      lookup? i Ns ≡ nothing
   →  -----------------------------
      case (constr i Ms) Ns —→ error

  E-force-ƛ :
      -------------------
      force (ƛ M) —→ error

  E-force-con :

      ---------------------
      force (con c) —→ error

  E-force-constr :
      ---------------------------
      force (constr i Ms) —→ error

  E-force-builtin :
      BApp M zero (suc n)
   →  -------------------
      force M —→ error

  E-·-builtin :
      BApp M (suc m) n
   →  ----------------------
      M · N —→ error

  E-·-con :

      -------------------
      con c · M —→ error

  E-·-delay :
      ---------------------
      delay M · N —→ error

  E-·-constr :
      All Value Vs               -- See Note [Value conditions for determinism]
   →  -------------------------
      constr i Vs · N —→ error

  E-case-ƛ :

      ---------------------
      case (ƛ M) Ms —→ error

  E-case-delay :

      -------------------------
      case (delay M) Ms —→ error

  E-case-con :

      -----------------------
      case (con c) Ms —→ error

  E-case-builtin :
      BApp M m (suc n)
   →  ----------------------
      case M Ms —→ error



  -- error rules (propagation)

  E-·₁ :
      -----------------
      error · N —→ error

  E-·₂ :
      Value V                   -- See Note [Value conditions for determinism]
   →  -----------------
      V · error —→ error

  E-force :
      -------------------
      force error —→ error

  E-constr-here :
      -----------------------------
      constr i (error ∷ Ms) —→ error

  E-constr-there :
      Value V                   -- See Note [Value conditions for determinism]
   →  constr i Ms —→ error
   →  -------------------------
      constr i (V ∷ Ms) —→ error

  E-case-error :

      ---------------------
      case error Ms —→ error
```

Note [Value conditions for determinism]

In rules like `E-·₂` there is a condition `Value V` which is necessary.
Otherwise determinism does not hold, and e.g. `M · error` could step in two
different ways.


## Multi-step relation

A term can take zero or more steps.

```
infix 5 _—→*_
infixr 5 _∷_

data _—→*_ : 0 ⊢ → 0 ⊢ → Set where
  [] :
      ------
      M —→* M

  _∷_ :
      M —→  L
   →  L —→* N
      ------
   →  M —→* N
```

The multi-step relation is transitive.

```
—→*-trans :
    M —→* L
 →  L —→* N
    ------
 →  M —→* N
—→*-trans [] M→*N = M→*N
—→*-trans (M→L ∷ L→*N) [] = M→L ∷ L→*N
—→*-trans (M→Q ∷ Q→*L) (L→R ∷ R→*N) = M→Q ∷ (—→*-trans Q→*L (L→R ∷ R→*N))
```

Single-step rules admit a multi-step version. By convention, this is the rule
name suffixed with a *.

```
β-ƛ* :
    Value V
 →  N —→* V
 →  M [ V ] —→* W
 →  --------------
    (ƛ M) · N —→* W
β-ƛ* VV [] M[V]—→*
  = β-ƛ VV
  ∷ M[V]—→*
β-ƛ* VV (N—→L ∷ L—→*V) M[V]—→*
  = ξ-·₂ (ƛ _) N—→L
  ∷ β-ƛ* VV L—→*V M[V]—→*

ξ-constr-here* :
    M —→* N
 →  ---------------------------------------
    constr i (M ∷ Ms) —→* constr i (N ∷ Ms)
ξ-constr-here* [] = []
ξ-constr-here* (M—→L ∷ L—→*N) = ξ-constr-here M—→L ∷ ξ-constr-here* L—→*N

constr—→*constr :
   constr i Ms —→ L
   → L —→* constr i Ns
   → ∃ λ Ls → L ≡ constr i Ls
constr—→*constr step@(ξ-constr-here _) _ = _ , refl
constr—→*constr (ξ-constr-there x step) steps = _ , refl
constr—→*constr E-constr-here (() ∷ steps)
constr—→*constr (E-constr-there x step) (() ∷ steps)

ξ-constr-there* :
    Value V
 →  constr i Ms —→* constr i Ns
 →  --------------------------------------
    constr i (V ∷ Ms) —→* constr i (V ∷ Ns)
ξ-constr-there* v [] = []
ξ-constr-there* v (constr—→ ∷ constr—→*)
  with constr—→*constr constr—→ constr—→*
... | Ls , refl
  with ξ-constr-there* v constr—→*
... | steps = ξ-constr-there v constr—→ ∷ steps


ξ-force* :
    M —→* N
 →  -------------------
    force M —→* force N
ξ-force* [] = []
ξ-force* (M→L ∷ L—→*N) = ξ-force M→L ∷ ξ-force* L—→*N

ξ-·₁* :
    M —→* N
 →  ----------------
    M · L —→* N · L
ξ-·₁* [] = []
ξ-·₁* (M—→M' ∷ M—→*N) = ξ-·₁ M—→M' ∷ ξ-·₁* M—→*N

ξ-·₂* :
      Value V
   →  M —→* N
   →  ---------------
      V · M —→* V · N
ξ-·₂* VV [] = []
ξ-·₂* VV (M—→L ∷ L—→*N) = ξ-·₂ VV M—→L ∷ ξ-·₂* VV L—→*N
```


## Termination

A term is terminating if it can take a sequence of steps to a `Value`.

```
infix 5 _↓

data _↓ : 0 ⊢ → Set where
  terminates :
   ∀  V
   →  Value V
   →  M —→* V
   →  ------
      M ↓

_∷↓_ : M —→ N → N ↓ → M ↓
M—→N ∷↓ terminates _ VL N—→*L = terminates _ VL (M—→N ∷ N—→*L)

Value-↓ : Value M → M ↓
Value-↓ VM = terminates _ VM []
```

A similar predicate for terms terminating with an unsaturated `BApp`. The type
includes the remaining number of type arguments and (non-zero) remaining term
arguments.

```
data _↓[_,_] : 0 ⊢ → ℕ → ℕ → Set where
  terminates :
      (B : 0 ⊢)
   →  BApp B n (suc m)
   →  M —→* B
   →  ----------------
      M ↓[ n , suc m ]

_∷↓[,]_ : M —→ N → N ↓[ n , m ] → M ↓[ n , m ]
M—→N ∷↓[,] (terminates _ BL N—→*L) = terminates _ BL (M—→N ∷ N—→*L)

BApp-↓[,] : BApp M n (suc m) → M ↓[ n , suc m ]
BApp-↓[,] BM = terminates _ BM []
```


## Multi-step reasoning syntax

Syntax for multi-step reasoning with `-→*`. Allows small steps and equality
proofs too.

```
module —→*-Reasoning where

  open import Relation.Binary.Reasoning.Syntax

  start : M —→* N → M —→* N
  start steps = steps

  stop : M —→* M
  stop = []

  step : M ≡ N → N —→* L → M —→* L
  step refl steps = steps

  open begin-syntax _—→*_ start public
  open ⟶*-syntax _—→*_ _—→*_ —→*-trans public
  open ⟶-syntax {R = _—→_} _—→*_ _—→*_ _∷_ public
  open end-syntax _—→*_ stop public
  open ≡-syntax _—→*_ step public
```

Examples.

```
private module Examples where

  open import Data.Fin
  open —→*-Reasoning

  ID : 0 ⊢
  ID = ƛ (` zero)

  ID₃ : ID · ID · ID —→* ID
  ID₃ =
    begin
      ID · ID · ID
                              ≡⟨⟩
      (ID · ID) · ID
                              ≡⟨⟩
      (ƛ (` zero) · ID) · ID
                              ⟶⟨ ξ-·₁ (β-ƛ (ƛ _))⟩
      ID · ID
                              ≡⟨⟩
      (ƛ (` zero)) · ID
                              ⟶⟨ β-ƛ (ƛ _)⟩
      ID
    ∎


  Ω : 0 ⊢
  Ω = (ƛ (` zero · ` zero)) · (ƛ (` zero · ` zero))

  Ω-loops : Ω —→* Ω
  Ω-loops =
    begin
      Ω
         ⟶⟨ β-ƛ (ƛ _)⟩
      Ω
    ∎
```


## Termination reasoning syntax

Syntax for termination (`_↓` or `_↓[_,_]`). Its use is similar to the above
multi-step reasoning, but since it's not a binary relation, it doesn't reuse
Reasoning modules from stdlib.

This module is parametrised, so it can be used for both `_↓` and `_↓[_,_]`.

```
module TerminationReasoning
  (_↓ : 0 ⊢ → Set)
  (_∷↓_ : ∀ {M N} → M —→ N → N ↓ → M ↓)
  (Value : 0 ⊢ → Set)
  (Value-↓ : ∀ {M} → Value M → M ↓)
  where

  infix 1 begin_

  infixr 2 _≡⟨⟩_
  infixr 2 _≡⟨_⟩_
  infixr 2 _—→⟨_⟩_
  infixr 2 _—→*⟨_⟩_

  infix 3 _∎
  infix 3 _ᵥ⟨_⟩
  infix 3 _↓⟨_⟩
```

Reasoning steps.

```
  begin_ : M ↓ → M ↓
  begin_ M↓ = M↓

  _≡⟨_⟩_ : (M : 0 ⊢) → M ≡ N → N ↓ → M ↓
  _ ≡⟨ refl ⟩ N↓ = N↓

  _≡⟨⟩_ : (M : 0 ⊢) → M ↓ → M ↓
  _ ≡⟨⟩ M↓ = M↓

  _—→⟨_⟩_ : (M : 0 ⊢) → M —→ N → N ↓ → M ↓
  M —→⟨ M—→N ⟩ N↓ = M—→N ∷↓ N↓

  _—→*⟨_⟩_ : (M : 0 ⊢) → M —→* N → N ↓ → M ↓
  M —→*⟨ [] ⟩ N↓ = N↓
  M —→*⟨ M—→L ∷ L—→*N ⟩ N↓ =
    M
       —→⟨ M—→L ⟩
    _
       —→*⟨ L—→*N ⟩
    N↓
```

The final reasoning step should either conclude that the current term `M` is a
value `M ᵥ⟨ P ⟩` or that it is terminating `M ↓⟨ Q ⟩`, where `P` proves that `M`
is a value, or `Q` proves that M terminates.

```
  _ᵥ⟨_⟩ : (M : 0 ⊢) → Value M → M ↓
  _ ᵥ⟨ VM ⟩ = Value-↓ VM

  _↓⟨_⟩ : (M : 0 ⊢) → M ↓ → M ↓
  _ ↓⟨ M↓ ⟩ = M↓
```

The `∎` symbol is cosmetic, because it is familiar from stdlib reasoning syntax.

```
  _∎ : M ↓ → M ↓
  M↓ ∎ = M↓
```

Two instantiations of the module.

```
module ↓-Reasoning =
  TerminationReasoning
    _↓
    _∷↓_
    Value
    Value-↓
```

This module is to be applied to the remaining number of forces and arguments of
the builtin.

```
module ↓[,]-Reasoning n m =
  TerminationReasoning
    _↓[ n , suc m ]
    _∷↓[,]_
    (λ M → BApp M n (suc m))
    BApp-↓[,]
```

## Reasoning examples

```
private module ↓-Examples where

  open import Data.Fin
  open ↓-Reasoning

  ID : 0 ⊢
  ID = ƛ (` zero)

  ID₂ : ID · ID ↓
  ID₂ =
    begin
      ID · ID
                         ≡⟨⟩
      (ƛ (` zero)) · ID
                         —→⟨ β-ƛ (ƛ _) ⟩
      ID
                         ᵥ⟨ ƛ _ ⟩
    ∎

  ID₃ : ID · ID · ID ↓
  ID₃ =
    begin
      ID · ID · ID
                         ≡⟨⟩
      (ID · ID) · ID
                         —→⟨ ξ-·₁ (β-ƛ (ƛ _)) ⟩
      ID · ID
                         ↓⟨ ID₂ ⟩ -- we already know this terminates

    ∎
```

```
private module ↓[,]-Examples where

  open import Data.Fin
  open import Builtin.Signature
  open import Utils using (mkByteString)

  open Builtin.Builtin
  open RawU using (tmCon)
```

This example terminates as a partially-applied built-in which expects one more argument.

```text
(ƛ x. equalsByteString x) "xyz"
—→
equalsByteString "xyz"
```

```
  M₀ : 0 ⊢
  M₀ = (ƛ (builtin equalsByteString · (` zero)))
         · con (tmCon bytestring (mkByteString "xyz"))


  M₀↓[,] : M₀ ↓[ 0 , 1 ]
  M₀↓[,] =
    begin
      M₀
          —→⟨ β-ƛ (con _) ⟩
      builtin equalsByteString · con (tmCon bytestring (mkByteString "xyz"))
          ᵥ⟨ builtin _ · con _ ⟩
    ∎
    where
      open ↓[,]-Reasoning _ _

```

Note that the module parameters can be inferred from the type signature of `M₀↓[,]`.
