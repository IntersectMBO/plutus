---
title: Untyped renaming and substitution
layout: page
---

```
module Untyped.RenamingSubstitution where
```

## Imports

```
open import Function using (id;_∘_)
open import Data.Nat using (ℕ;suc;zero)
open import Data.Fin using (Fin;suc;zero)
open import Data.List using (List;_∷_;[])
open import Relation.Binary.PropositionalEquality using (_≡_;refl;sym;trans;cong;cong₂)

open import Utils using (Maybe;nothing;just)
open import Untyped using (_⊢)
open _⊢
```

## Renaming

```
Ren : ℕ → ℕ → Set
Ren n m = Fin n → Fin m

lift : {n m : ℕ} → Ren n m → Ren (suc n) (suc m)
lift ρ zero = zero
lift ρ (suc x) = suc (ρ x)

renList  : {n m : ℕ} → Ren n m → List (n ⊢) → List (m ⊢)
ren : {n m : ℕ} → Ren n m → n ⊢ → m ⊢
ren ρ (` x)         = ` (ρ x)
ren ρ (ƛ t)         = ƛ (ren (lift ρ) t)
ren ρ (t · u)       = ren ρ t · ren ρ u
ren ρ (force t)     = force (ren ρ t)
ren ρ (delay t)     = delay (ren ρ t)
ren ρ (con tcn)     = con tcn
ren ρ (builtin b)   = builtin b
ren ρ error         = error
ren ρ (constr i xs) = constr i (renList ρ xs)
ren ρ (case x ts)   = case (ren ρ x) (renList ρ ts)

renList ρ [] = []
renList ρ (x ∷ xs) = ren ρ x ∷ renList ρ xs

weaken : {n : ℕ} → n ⊢ → suc n ⊢
weaken t = ren suc t
```

Proofs that renaming forms a functor

```
lift-cong : ∀{n m}
    {ρ ρ' : Ren n m}
  → (∀ x → ρ x ≡ ρ' x)
  → (x : Fin (suc n))
    --------------------
  → lift ρ x ≡ lift ρ' x
lift-cong p zero  = refl
lift-cong p (suc x) = cong suc (p x)

renList-cong : ∀{n m}
    {ρ ρ' : Ren n m}
  → (∀ x → ρ x ≡ ρ' x)
  → (t : List (n ⊢))
  → renList ρ t ≡ renList ρ' t

ren-cong : ∀{n m}
    {ρ ρ' : Ren n m}
  → (∀ x → ρ x ≡ ρ' x)
  → (t : n ⊢)
  → ren ρ t ≡ ren ρ' t
ren-cong p (` x)         = cong ` (p x)
ren-cong p (ƛ t)         = cong ƛ (ren-cong (lift-cong p) t)
ren-cong p (t · u)       = cong₂ _·_ (ren-cong p t) (ren-cong p u)
ren-cong p (force t)     = cong force (ren-cong p t)
ren-cong p (delay t)     = cong delay (ren-cong p t)
ren-cong p (con c)       = refl
ren-cong p (builtin b)   = refl
ren-cong p error         = refl
ren-cong p (constr i xs) = cong (constr i) (renList-cong p xs)
ren-cong p (case t ts)   = cong₂ case (ren-cong p t) (renList-cong p ts)

renList-cong p [] = refl
renList-cong p (x ∷ xs) = cong₂ _∷_ (ren-cong p x) (renList-cong p xs)

lift-id : ∀{n}(x : Fin (suc n)) → id x ≡ lift id x
lift-id zero  = refl
lift-id (suc x) = refl

lift-comp : ∀{n m o}(g : Ren n m)(f : Ren m o)(x : Fin (suc n))
  → lift (f ∘ g) x ≡ lift f (lift g x)
lift-comp g f zero  = refl
lift-comp g f (suc x) = refl

renList-id : ∀{n}(ts : List (n ⊢)) → ts ≡ renList id ts
ren-id : ∀{n}(t : n ⊢) → t ≡ ren id t
ren-id (` x)         = refl
ren-id (ƛ t)         = cong ƛ (trans (ren-id t) (ren-cong lift-id t))
ren-id (t · u)       = cong₂ _·_ (ren-id t) (ren-id u)
ren-id (force t)     = cong force (ren-id t)
ren-id (delay t)     = cong delay (ren-id t)
ren-id (con c)       = refl
ren-id (builtin b)   = refl
ren-id error         = refl
ren-id (constr i xs) = cong (constr i) (renList-id xs)
ren-id (case t ts)   = cong₂ case (ren-id t) (renList-id ts)

renList-id [] = refl
renList-id (x ∷ ts) = cong₂ _∷_ (ren-id x) (renList-id ts)


renList-comp : ∀{n m o}(g : Ren n m)(f : Ren m o)(t : List (n ⊢))
  → renList (f ∘ g) t ≡ renList f (renList g t)
ren-comp : ∀{n m o}(g : Ren n m)(f : Ren m o)(t : n ⊢)
  → ren (f ∘ g) t ≡ ren f (ren g t)
ren-comp ρ ρ' (` x)            = refl
ren-comp ρ ρ' (ƛ t)            = cong ƛ (trans
  (ren-cong (lift-comp ρ ρ') t)
  (ren-comp (lift ρ) (lift ρ') t))
ren-comp ρ ρ' (t · u)      = cong₂ _·_ (ren-comp ρ ρ' t) (ren-comp ρ ρ' u)
ren-comp ρ ρ' (force t)    = cong force (ren-comp ρ ρ' t)
ren-comp ρ ρ' (delay t)    = cong delay (ren-comp ρ ρ' t)
ren-comp ρ ρ' (con c)      = refl
ren-comp ρ ρ' (builtin b)  = refl
ren-comp ρ ρ' error        = refl
ren-comp ρ ρ' (constr i xs) = cong (constr i) (renList-comp ρ ρ' xs)
ren-comp ρ ρ' (case t ts)   = cong₂ case (ren-comp ρ ρ' t) (renList-comp ρ ρ' ts)

renList-comp ρ ρ' [] = refl
renList-comp ρ ρ' (x ∷ xs) = cong₂ _∷_ (ren-comp ρ ρ' x) (renList-comp ρ ρ' xs)
```

## Substitution

```
Sub : ℕ → ℕ → Set
Sub n m = Fin n → m ⊢

lifts : {n m : ℕ} → Sub n m → Sub (suc n) (suc m)
lifts ρ zero = ` zero
lifts ρ (suc x) = ren suc (ρ x)

subList : {n m : ℕ} → Sub n m → List (n ⊢) → List (m ⊢)
sub : {n m : ℕ} → Sub n m → n ⊢ → m ⊢
sub σ (` x)         = σ x
sub σ (ƛ t)         = ƛ (sub (lifts σ) t)
sub σ (t · u)       = sub σ t · sub σ u
sub σ (force t)     = force (sub σ t)
sub σ (delay t)     = delay (sub σ t)
sub σ (con tcn)     = con tcn
sub σ (builtin b)   = builtin b
sub σ error         = error
sub σ (constr i xs) = constr i (subList σ xs)
sub σ (case x ts)  = case (sub σ x) (subList σ ts)

subList σ [] = []
subList σ (x ∷ xs) = sub σ x ∷ subList σ xs

extend : ∀{n m} → Sub n m → m ⊢ → Sub (suc n) m
extend σ t zero  = t
extend σ t (suc x) = σ x

_↑ˢ : ∀{n m} → Sub n m → Sub n (suc m)
_↑ˢ σ x = weaken (σ x)

_[_] : ∀{n} → suc n ⊢ → n ⊢ → n ⊢
t [ u ] = sub (extend ` u) t
```

Proofs that substitution forms a monad

```
lifts-cong : ∀{n m}{σ σ' : Sub n m}
  → (∀ x → σ x ≡ σ' x)
  → (x : Fin (suc n))
  → lifts σ x ≡ lifts σ' x
lifts-cong p zero  = refl
lifts-cong p (suc x) = cong (ren suc) (p x)

subList-cong : ∀{n m}{σ σ' : Sub n m}
  → (∀ x → σ x ≡ σ' x)
  → (ts : List (n ⊢))
  → subList σ ts ≡ subList σ' ts
sub-cong : ∀{n m}{σ σ' : Sub n m}
  → (∀ x → σ x ≡ σ' x)
  → (t : n ⊢)
  → sub σ t ≡ sub σ' t
sub-cong p (` x)         = p x
sub-cong p (ƛ t)         = cong ƛ (sub-cong (lifts-cong p) t)
sub-cong p (t · u)       = cong₂ _·_ (sub-cong p t) (sub-cong p u)
sub-cong p (force t)     = cong force (sub-cong p t)
sub-cong p (delay t)     = cong delay (sub-cong p t)
sub-cong p (con c)       = refl
sub-cong p (builtin b)   = refl
sub-cong p error         = refl
sub-cong p (constr i xs) = cong (constr i) (subList-cong p xs)
sub-cong p (case t ts)   = cong₂ case (sub-cong p t) (subList-cong p ts)

subList-cong p [] = refl
subList-cong p (x ∷ xs) = cong₂ _∷_ (sub-cong p x) (subList-cong p xs)

lifts-id : ∀{n}(x : Fin (suc n)) → ` x ≡ lifts ` x
lifts-id zero  = refl
lifts-id (suc x) = refl

subList-id : ∀{n}(ts : List (n ⊢)) → ts ≡ subList ` ts
sub-id : ∀{n}(t : n ⊢) → t ≡ sub ` t
sub-id (` x)         = refl
sub-id (ƛ t)         = cong ƛ (trans (sub-id t) (sub-cong lifts-id t))
sub-id (t · u)       = cong₂ _·_ (sub-id t) (sub-id u)
sub-id (force t)     = cong force (sub-id t)
sub-id (delay t)     = cong delay (sub-id t)
sub-id (con c)       = refl
sub-id (builtin b)   = refl
sub-id error         = refl
sub-id (constr i xs) = cong (constr i) (subList-id xs)
sub-id (case t ts)   = cong₂ case (sub-id t) (subList-id ts)

subList-id [] = refl
subList-id (x ∷ xs) = cong₂ _∷_ (sub-id x) (subList-id xs)

lifts-lift : ∀{n m o}(g : Ren n m)(f : Sub m o)(x : Fin (suc n))
  → lifts (f ∘ g) x ≡ lifts f (lift g x)
lifts-lift g f zero  = refl
lifts-lift g f (suc x) = refl

subList-ren : ∀{n m o}(ρ : Ren n m)(σ : Sub m o)(xs : List (n ⊢))
            → subList (σ ∘ ρ) xs ≡ subList σ (renList ρ xs)
sub-ren : ∀{n m o}(ρ : Ren n m)(σ : Sub m o)(t : n ⊢)
  → sub (σ ∘ ρ) t ≡ sub σ (ren ρ t)
sub-ren ρ σ (` x)         = refl
sub-ren ρ σ (ƛ t)         = cong ƛ (trans
  (sub-cong (lifts-lift ρ σ) t)
  (sub-ren (lift ρ) (lifts σ) t))
sub-ren ρ σ (t · u)       = cong₂ _·_ (sub-ren ρ σ t) (sub-ren ρ σ u)
sub-ren ρ σ (force t)     = cong force (sub-ren ρ σ t)
sub-ren ρ σ (delay t)     = cong delay (sub-ren ρ σ t)
sub-ren ρ σ (con c)       = refl
sub-ren ρ σ (builtin b)   = refl
sub-ren ρ σ error         = refl
sub-ren ρ σ (constr i xs) = cong (constr i) (subList-ren ρ σ xs)
sub-ren ρ σ (case t ts)   = cong₂ case (sub-ren ρ σ t) (subList-ren ρ σ ts)

subList-ren ρ σ [] = refl
subList-ren ρ σ (x ∷ xs) = cong₂ _∷_ (sub-ren ρ σ x) (subList-ren ρ σ xs)

ren-lift-lifts : ∀{n m o}(g : Sub n m)(f : Ren m o)(x : Fin (suc n))
  → lifts (ren f ∘ g) x ≡ ren (lift f) (lifts g x)
ren-lift-lifts g f zero  = refl
ren-lift-lifts g f (suc x) = trans
  (sym (ren-comp f suc (g x)))
  (ren-comp suc (lift f) (g x))

renList-sub : ∀{n m o}(σ : Sub n m)(ρ : Ren m o)(xs : List (n ⊢))
            → subList (ren ρ ∘ σ) xs ≡ renList ρ (subList σ xs)
ren-sub : ∀{n m o}(σ : Sub n m)(ρ : Ren m o)(t : n ⊢)
  → sub (ren ρ ∘ σ) t ≡ ren ρ (sub σ t)
ren-sub σ ρ (` x)         = refl
ren-sub σ ρ (ƛ t)         = cong ƛ (trans
  (sub-cong (ren-lift-lifts σ ρ) t)
  (ren-sub (lifts σ) (lift ρ) t))
ren-sub σ ρ (t · u)       = cong₂ _·_ (ren-sub σ ρ t) (ren-sub σ ρ u)
ren-sub σ ρ (force t)     = cong force (ren-sub σ ρ t)
ren-sub σ ρ (delay t)     = cong delay (ren-sub σ ρ t)
ren-sub σ ρ (con c)       = refl
ren-sub σ ρ (builtin b)   = refl
ren-sub σ ρ error         = refl
ren-sub σ ρ (constr i xs) = cong (constr i) (renList-sub σ ρ xs)
ren-sub σ ρ (case t ts)   = cong₂ case (ren-sub σ ρ t) (renList-sub σ ρ ts)

renList-sub σ ρ [] = refl
renList-sub σ ρ (x ∷ xs) = cong₂ _∷_ (ren-sub σ ρ x) (renList-sub σ ρ xs)

lifts-comp : ∀{n m o}(g : Sub n m)(f : Sub m o)(x : Fin (suc n))
  → lifts (sub f ∘ g) x ≡ sub (lifts f) (lifts g x)
lifts-comp g f zero  = refl
lifts-comp g f (suc x) = trans
  (sym (ren-sub f suc (g x)))
  (sub-ren suc (lifts f) (g x))


subList-comp : ∀{n m o}(g : Sub n m)(f : Sub m o)(xs : List (n ⊢))
             → subList (sub f ∘ g) xs ≡ subList f (subList g xs)
sub-comp : ∀{n m o}(g : Sub n m)(f : Sub m o)(t : n ⊢)
  → sub (sub f ∘ g) t ≡ sub f (sub g t)
sub-comp g f (` x)       = refl
sub-comp g f (ƛ t)       =
  cong ƛ (trans (sub-cong (lifts-comp g f) t) (sub-comp (lifts g) (lifts f) t))
sub-comp g f (t · u)       = cong₂ _·_ (sub-comp g f t) (sub-comp g f u)
sub-comp g f (force t)     = cong force (sub-comp g f t)
sub-comp g f (delay t)     = cong delay (sub-comp g f t)
sub-comp g f (con c)       = refl
sub-comp g f (builtin b)   = refl
sub-comp g f error         = refl
sub-comp g f (constr i xs) = cong (constr i) (subList-comp g f xs)
sub-comp g f (case t ts)   = cong₂ case (sub-comp g f t) (subList-comp g f ts)

subList-comp g f [] = refl
subList-comp g f (x ∷ xs) = cong₂ _∷_ (sub-comp g f x) (subList-comp g f xs)
```

## Properties of extend

```
open Relation.Binary.PropositionalEquality.≡-Reasoning
private variable
  m n : ℕ
  M N : n ⊢
```

Composing a singleton substitution with a lifted substitution is the same as
extending the latter directly.

```
extend-lifts :
    (N : m ⊢)
    (σ : Sub n m)
    (x : Fin (suc n))
 →  -----------------------------------------------
    (sub (extend ` N) ∘ lifts σ) x ≡ (extend σ N) x

extend-lifts N σ zero = refl
extend-lifts N σ (suc x) =
  begin
    (sub (extend ` N) ∘ lifts σ) (suc x)
                                            ≡⟨⟩
    sub (extend ` N) (lifts σ (suc x))
                                            ≡⟨⟩
    sub (extend ` N) (ren suc (σ x))
                                            ≡⟨ sym (sub-ren _ _ (σ x)) ⟩
    sub (extend ` N ∘ suc) (σ x)
                                            ≡⟨ sub-cong (λ _ → refl) (σ x) ⟩
    sub ` (σ x)
                                            ≡⟨ sym (sub-id _) ⟩
    σ x
  ∎
```

Performing a singleton substitution after another lifted substitution is the
same as substituting once with an extended substitution.

```
sub-extend :
    (σ : Sub n m)
    (M : suc n ⊢)
    (N : m ⊢)
 →  --------------------------------------------
    (sub (lifts σ) M) [ N ] ≡ sub (extend σ N) M

sub-extend σ M N =
  begin
    (sub (lifts σ) M) [ N ]
                                          ≡⟨⟩
    sub (extend ` N) (sub (lifts σ) M)
                                          ≡⟨ sym (sub-comp _ _ M) ⟩
    sub (sub (extend ` N) ∘ lifts σ) M
                                          ≡⟨ sub-cong (extend-lifts _ _) M ⟩
    sub (extend σ N) M
  ∎
```
