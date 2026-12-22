---
title: Contextual Equivalence
layout: page
---

```
module Untyped.ContextualEquivalence where
```

## Imports

```
open import Untyped using (_⊢; case; builtin; _·_; force; `; ƛ; delay; con; constr; error)
open import Untyped.RenamingSubstitution using (_[_])
open import Data.Maybe using (Maybe; just; nothing)
open import RawU using (TmCon)
open import Builtin using (Builtin;decBuiltin)
open import Untyped.Reduction using (Value;_⟶_;_⟶*_;value-¬⟶;⟶-¬value;⟶-det)
open import Data.Empty using (⊥;⊥-elim)
open import Data.Product using (Σ; _,_; ∃; Σ-syntax; ∃-syntax; _×_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as Eq
open Eq using (subst;sym;cong;cong₂;trans)
```
## Contexts
```
variable
  X Y : Set

data _⊢-⇛_⊢ : Set → Set → Set₁ where
  □ : X ⊢-⇛ X ⊢
  ƛ□ : (𝒞 : X ⊢-⇛ (Maybe Y) ⊢)
     → X ⊢-⇛ Y ⊢
  _□·_ :
       (𝒞 : X ⊢-⇛ Y ⊢)
       (M : Y ⊢)
       → ------------------------
       X ⊢-⇛ Y ⊢
  _·□_ :
       (L : Y ⊢)
       (𝒞 : X ⊢-⇛ Y ⊢)
       → ------------------------
       X ⊢-⇛ Y ⊢

_⟨_⟩ : (X ⊢-⇛ Y ⊢) → X ⊢ → Y ⊢
□ ⟨ t ⟩ = t
(ƛ□ 𝒞)⟨ t ⟩ = ƛ (𝒞 ⟨ t ⟩)
(𝒞 □· M) ⟨ P ⟩ = (𝒞 ⟨ P ⟩) · M
(L ·□ 𝒞) ⟨ P ⟩ = L · (𝒞 ⟨ P ⟩)

```
## Stable Contexts
```
open import Data.Product using (Σ; _,_; ∃; Σ-syntax; ∃-syntax; _×_; proj₁; proj₂)
open import Relation.Nullary using (¬_)

data Irreducible : (X ⊢) → Set₁ where
  irreducible : {x : X ⊢} → ¬ (∃[ y ] x ⟶ y) → Irreducible x

data Stable : (X ⊢-⇛ Y ⊢) → Set₁ where
  □ : Stable {X} □
  ƛ : {𝒞 : X ⊢-⇛ (Maybe Y) ⊢} → Stable 𝒞 → Stable (ƛ□ 𝒞) -- Should this always be "stable" since λs are Values?
  _□·_ : {𝒞 : X ⊢-⇛ Y ⊢}
           {M : Y ⊢}
           → Stable 𝒞
           → Value M
           → ------------------------
           Stable (𝒞 □· M)
  _·□_ : {M : Y ⊢}
           {𝒞 : X ⊢-⇛ Y ⊢}
           → Value M
           → Stable 𝒞
           → ------------------------
           Stable (M ·□ 𝒞)



```
## Termination
```
_⇓ : X ⊢ → Set
M ⇓ = ∃[ V ] ((Value V) × (M ⟶* V))
```
## Equivalence
```
_iff_ : Set → Set → Set
A iff B = (A → B) × (B → A)

_≃_ : X ⊢ → X ⊢ → Set₁
M ≃ N = ∀ (𝒞 : _ ⊢-⇛ ⊥ ⊢) → ((𝒞 ⟨ M ⟩) ⇓) iff ((𝒞 ⟨ N ⟩) ⇓)

```
## Properties
```
refl-≃ : ∀ (M : X ⊢) → M ≃ M
refl-≃ = λ M 𝒞 → (λ z → z) , (λ z → z)

tran-≃ : ∀ (L M N : X ⊢) → L ≃ M → M ≃ N → L ≃ N
tran-≃ L M N L≃M M≃N 𝒞 = ( (λ L⇓ → M≃N 𝒞 .proj₁ (L≃M 𝒞 .proj₁ L⇓)) , (λ N⇓ → L≃M 𝒞 .proj₂ (M≃N 𝒞 .proj₂ N⇓)) )

value-⇓ : ∀(M : X ⊢) → Value M → M ⇓
value-⇓ m p = m , p , _⟶*_.refl

⟶-⇓ : ∀(M N : X ⊢) → M ⟶ N → M ⇓ → N ⇓
⟶-⇓ M N M⟶N (v , Vv , _⟶*_.refl) = ⊥-elim (value-¬⟶ Vv (N , M⟶N))
⟶-⇓ M N M⟶N (v , Vv , _⟶*_.trans M⟶P P⟶*v) rewrite ⟶-det M⟶N M⟶P = v , (Vv , P⟶*v)
--⟶-⇓ M N M⟶N (v , Vv , _⟶*_.trans M⟶P P⟶*v) = v , (Vv , subst (λ Q → Q ⟶* v) (⟶-det M⟶P M⟶N) P⟶*v)

⟶*-⇓ : ∀(M N : X ⊢) → M ⟶* N → M ⇓ → N ⇓
⟶*-⇓ M N _⟶*_.refl M⇓ = M⇓
⟶*-⇓ M N (_⟶*_.trans {P = P} M⟶P P⟶*N) M⇓ = ⟶*-⇓ P N P⟶*N (⟶-⇓ M P M⟶P M⇓)
--⟶*-⇓ M N (_⟶*_.trans M⟶P P⟶*N) (v , Vv , _⟶*_.refl) = ⊥-elim (value-¬⟶ Vv (_ , M⟶P))
--⟶*-⇓ M N (_⟶*_.trans M⟶P P⟶*N) (v , Vv , _⟶*_.trans M⟶Q Q⟶*v) rewrite ⟶-det M⟶P M⟶Q
--                               = ⟶*-⇓ _ N P⟶*N (v , Vv , Q⟶*v)

𝒞-⟶ : ∀ (𝒞 : X ⊢-⇛ ⊥ ⊢) {M N : X ⊢} → Stable 𝒞 → M ⟶ N → 𝒞 ⟨ M ⟩ ⟶ 𝒞 ⟨ N ⟩
𝒞-⟶ □ S M⟶N = M⟶N
𝒞-⟶ (ƛ□ 𝒞) S M⟶N = {!!}
𝒞-⟶ (𝒞 □· M) S M⟶N = {!!} --_⟶_.ξ₁ (𝒞-⟶ 𝒞 M⟶N)
𝒞-⟶ (L ·□ 𝒞) S M⟶N = {!!}

-- Evaluation contexts instead...
--
-- ℰ ⟨ subst σ M ⟩ ⇓ → ℰ ⟨ subst σ N ⟩ ⇓
-- σ is a "closing substitution"
-- If M in Env Γ then everything in Γ is mapped to a term in ⊥

𝒞⇓ : ∀ (𝒞 : X ⊢-⇛ ⊥ ⊢) {M N : X ⊢} → Stable 𝒞 → (M ⇓ → N ⇓) → 𝒞 ⟨ M ⟩ ⇓ → 𝒞 ⟨ N ⟩ ⇓
𝒞⇓ □ S M⇓→N⇓ 𝒞M⇓ = M⇓→N⇓ 𝒞M⇓
𝒞⇓ (ƛ□ 𝒞) S M⇓→N⇓ 𝒞M⇓ = (ƛ□ 𝒞 ⟨ _ ⟩) , Value.ƛ , _⟶*_.refl
𝒞⇓ (𝒞 □· R) {M} {N} (S □· VR) M⇓→N⇓ 𝒞M⇓ = {!!} , {!!} , {!!} -- If R is not a Value is this ever true?
𝒞⇓ (L ·□ 𝒞) {M} {N} (VL ·□ S) M⇓→N⇓ 𝒞M⇓ = {!!}

𝒞-⟶* : ∀ {𝒞 : X ⊢-⇛ ⊥ ⊢} {M N : X ⊢} → M ⟶* N → 𝒞 ⟨ M ⟩ ⟶* 𝒞 ⟨ N ⟩
𝒞-⟶* = {!!}

⟶*-≃ : ∀(M N : X ⊢) → M ⟶* N → M ≃ N
⟶*-≃ M N M⟶*N = λ 𝒞 → {!!} , {!!}
```
## Example
```

```
