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
term should have a terminating sequence of reduction steps (after closing it
with a value substitution).

```
open import Function using (_$_)
open import Data.Nat using (ℕ; suc; zero)
open import Data.Fin using (Fin; suc; zero)
open import Data.List using (List; _∷_; [])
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
open import Untyped.Reduction using (_—→_; _—→*_)
open import Untyped.RenamingSubstitution
open _—→_
open _—→*_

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

Closing substitutions are substitutions that map variables to closed values.

```
record Closing (σ : Sub n 0) : Set where
  constructor
    closing
  field
    lookup₀ : (v : Fin n) → Value (σ v)

open Closing
```

The field `lookup₀` maps variables to their `Value` proof.

A closing substitution can be extended with a `Value`.

```
extend₀ : Closing σ → Value M → Closing (extend σ M)
lookup₀ (extend₀ σ₀ VM) zero = VM
lookup₀ (extend₀ σ₀ VM) (suc v) = lookup₀ σ₀ v
```


## Open extension of terminating predicate

We extend the termination predicate `_↓` to open terms. Given an open term `M`,
we write `⊨ M ↓`, when closing `M` with an arbitrary closing substitution
terminates.

```
record ⊨_↓ (M : n ⊢) : Set where
  field
    close↓ : Closing σ → sub σ M ↓

open ⊨_↓
```

A corresponding extension for termination with a partially applied built-in
`_↓[_,_]`.

```
record ⊨_↓[_,_] (M : n ⊢) (n : ℕ) (m : ℕ): Set where
  field
    close↓ : Closing σ → sub σ M ↓[ n ,  m ]

open ⊨_↓[_,_]
```

Open built-in termination implies open termination, since any partially applied
built-in is also a value.

```
⊨↓[,]-⊨↓ :
    ⊨ M ↓[ n , suc m ]
 →  ------------------
    ⊨ M ↓
close↓ (⊨↓[,]-⊨↓ M↓) σ₀
  with close↓ M↓ σ₀
... | terminates _ BN M—→*N = terminates _ (bApp BN) M—→*N
```


## Preservation lemmas

Each of the rules of `Pure` preserves `⊨_↓`, which we prove as separate lemmas.

For example, consider the `force-delay` constructor of `Pure`.

```text
force-delay :
    Pure M
 →  ----------------------
    Pure (force (delay M))
```

Its corresponding preservation lemma is as follows.

```
force-delay-↓ :
    ⊨ M ↓
 →  -------------------
    ⊨ force (delay M) ↓

close↓ (force-delay-↓ {M = M} ⊨M↓) {σ} σ₀ =
  begin
    sub σ (force (delay M))
                              ≡⟨⟩
    force (delay (sub σ M))
                              —→⟨ β-force ⟩
    sub σ M
                              ↓⟨ close↓ ⊨M↓ σ₀ ⟩
  ∎
  where
    open ↓-Reasoning
```

The case of `force (delay M)` requires one reduction step of `β-force` in
addition to the reduction steps for `M`.


The `β-redex` first reduces the argument to a value `V`, then uses β reduction,
which effectively extends the substitution `σ` with `V`. This is again a closing
substitution, so applying it to the body of the lambda `M` will result in a
terminating term.

```
β-redex-↓ :
    ⊨ M ↓
  → ⊨ N ↓
  → ------------
    ⊨ (ƛ M) · N ↓
close↓ (β-redex-↓ {M = M} {N = N} ⊨M↓ ⊨N↓) {σ} σ₀
  with close↓ ⊨N↓ σ₀
... | terminates V VV σN—→*V =
  begin
    sub σ ((ƛ M) · N)
                                        ≡⟨⟩
    (ƛ (sub (lifts σ) M)) · sub σ N
                                        —→*⟨ ξ-·₂* (ƛ _) σN—→*V ⟩
    (ƛ (sub (lifts σ) M)) · V
                                        —→⟨ β-ƛ VV ⟩
    sub (lifts σ) M [ V ]
                                        ≡⟨ sub-extend σ M V ⟩
    sub (extend σ V) M
                                        ↓⟨ close↓ ⊨M↓ (extend₀ σ₀ VV) ⟩
  ∎
  where
    open ↓-Reasoning

```

Some cases are already a value after substitution, so they require no steps.

```
`-↓ :
    (x : Fin n)
 →  -------------
    ⊨ (` x) ↓
close↓ (`-↓ x) σ₀ = terminates _ (lookup₀ σ₀ x) []
```

```
ƛ-↓ :
    ---------
    ⊨ ƛ M ↓
close↓ ƛ-↓ σ₀ = terminates _ (ƛ _) []
```

```
delay-↓ :
    -------------
    ⊨ delay M ↓
close↓ delay-↓ σ₀ = terminates _ (delay _) []
```

```
con-↓ :
    -------------
    ⊨ con {n = n} c ↓
close↓ con-↓ σ₀ = terminates _ (con _) []
```

Preservation across constructors requires an additional lemma which states that
any reduction sequence that terminates with a value, must be a `constr` value.

```
constr↓constr :
    Value V
 →  constr i Ms —→* V
 →  ------------------------
    ∃ λ Vs → V ≡ constr i Vs
constr↓constr v [] = _ , refl
constr↓constr v (ξ-constr-here x ∷ L—→*V)
  with constr↓constr v L—→*V
... | _ , refl = _ , refl
constr↓constr v (ξ-constr-there _ _ ∷ L—→*V)
  with constr↓constr v L—→*V
... | _ , refl = _ , refl
constr↓constr (bApp ()) (E-constr-here ∷ [])
constr↓constr (bApp ()) (E-constr-there _ _ ∷ [])
```

```
constr-↓ :
    All ⊨_↓ Ms
 →  ---------------
    ⊨ constr i Ms ↓
close↓ (constr-↓ []) σ₀ = terminates _ (constr _ _ []) []
close↓ (constr-↓ {Ms = M ∷ Ms} {i = i} (M↓ ∷ Ms↓)) {σ = σ} σ₀
  with close↓ M↓ σ₀            | close↓ (constr-↓ {i = i} Ms↓) σ₀
...  | terminates V VV σM—→* | terminates W VW constr—→*
  with constr↓constr VW constr—→* | VW
...  | _ , refl                  | constr _ Vs VVs =
  begin
    sub σ (constr i (M ∷ Ms))
                                        ≡⟨⟩
    constr i (sub σ M ∷ subList σ Ms)
                                        —→*⟨ ξ-constr-here* σM—→* ⟩
    constr i (V ∷ subList σ Ms)
                                        —→*⟨ ξ-constr-there* VV constr—→* ⟩
    constr i (V ∷ Vs)
                                        ᵥ⟨ constr _ _ (VV ∷ VVs) ⟩
  ∎
  where
    open ↓-Reasoning
```

Similarly, all rules of `PBApp` preserve `⊨_↓[_,_]`.

```
builtin-↓ :
    (b : Builtin)
 →  -----------------------------------------------------------
    ⊨ builtin {n} b ↓[ fv (signature b) , args♯ (signature b) ]
close↓ (builtin-↓ b) σ₀ = terminates _ (builtin b) []
```

```
force-↓ :
     ⊨ M ↓[ suc n , suc m ]
  →  ------------------------
     ⊨ force M ↓[ n , suc m ]
close↓ (force-↓ {M = M} {n = n} {m = m} M↓) {σ} σ₀
  with close↓ M↓ σ₀
... | terminates B BN σM—→*N =
  begin
    sub σ (force M)
                       ≡⟨⟩
    force (sub σ M)
                       —→*⟨ ξ-force* σM—→*N ⟩
    force B
                       ᵥ⟨ force BN ⟩
  ∎
  where
    open ↓[,]-Reasoning n m
```

```
·-↓ :
    ⊨ M ↓[ 0 , suc (suc m)]
 →  ⊨ N ↓
 →  -----------------------
    ⊨ M · N ↓[ 0 , suc m ]
close↓ (·-↓ {M = M} {m = m} {N = N} M↓ N↓) {σ} σ₀
  with close↓ M↓ σ₀ | close↓ N↓ σ₀
... | terminates B BB σM—→* | terminates V VV σN—→* =
  begin
    sub σ (M · N)
                            ≡⟨⟩
    sub σ M · sub σ N
                            —→*⟨ ξ-·₁* σM—→* ⟩
    B · sub σ N
                            —→*⟨ ξ-·₂* (bApp BB) σN—→* ⟩
    B · V
                            ᵥ⟨ BB · VV ⟩
  ∎
  where
    open ↓[,]-Reasoning 0 m
```

## Soundness

The soundness property states that each term that is `Pure` (or `PBApp`)
terminates, given a closing substitution.

The proof is with induction on the predicate derivations using the preservation
lemmas.

```
Pure-↓  : Pure M → ⊨ M ↓
PBApp-↓ : PBApp M n (suc m) → ⊨ M ↓[ n , suc m ]
Pure-↓* : All Pure Ms → All ⊨_↓ Ms

Pure-↓ (force-delay PM) = force-delay-↓ (Pure-↓ PM)
Pure-↓ (β-redex PM PN)  = β-redex-↓ (Pure-↓ PM) (Pure-↓ PN)
Pure-↓ (` v)            = `-↓ v
Pure-↓ (constr i PMs)   = constr-↓ (Pure-↓* PMs)
Pure-↓ (bApp-force b)   = ⊨↓[,]-⊨↓ (PBApp-↓ b)
Pure-↓ (bApp-· b)       = ⊨↓[,]-⊨↓ (PBApp-↓ b)
Pure-↓ (bApp-builtin b) = ⊨↓[,]-⊨↓ (PBApp-↓ b)
Pure-↓ (delay M)        = delay-↓
Pure-↓ (ƛ M)            = ƛ-↓
Pure-↓ (con c)          = con-↓

PBApp-↓ (builtin b) = builtin-↓ b
PBApp-↓ (force M)   = force-↓ (PBApp-↓ M)
PBApp-↓ (M · N)     = ·-↓ (PBApp-↓ M) (Pure-↓ N)

Pure-↓* [] = []
Pure-↓* (PM ∷ PMs) = Pure-↓ PM ∷ Pure-↓* PMs
```
