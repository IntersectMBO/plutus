---
title: Untyped Reductions
layout: page
---

```
module Untyped.Reduction where
```

## Imports

```
open import Untyped using (_⊢; case; builtin; _·_; force; `; ƛ; delay; con; constr; error)
open import Untyped.RenamingSubstitution using (_[_]; Sub; sub)
open import Data.Maybe using (Maybe; just; nothing)
open import RawU using (TmCon)
open import Builtin using (Builtin; equals; decBuiltin; arity; arity₀)
open import Data.Product using (Σ; _,_; ∃; Σ-syntax; ∃-syntax; _×_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_; refl; cong; cong₂)
open import Relation.Nullary.Negation using (contradiction)
open import Data.Fin using (Fin; zero; suc)
open import Data.Nat using (ℕ; zero; suc; _<_; _≟_; _<?_; _≤_)
open import Data.Nat.Properties using (suc-injective)
open import Data.List using (List; []; _∷_)
open import Untyped.CEK using (BUILTIN'; lookup?; Env; env2sub)
open import Data.List.Relation.Unary.All using (All; _∷_; [])
open import Data.List.Relation.Unary.Any using (Any; here; there; map)
open import Data.List.Relation.Unary.All.Properties
open import Relation.Unary using (Pred; _⊆_)
open import Relation.Binary.PropositionalEquality using (subst; trans; sym)
open import Relation.Nullary using (yes;no)
open import Data.Empty using (⊥; ⊥-elim)
```
## Values

TEMPORARY until #8089 is merged

```
module Values where
  open import Untyped
  open import Data.Nat using (ℕ; zero; suc)
  open import Data.List using (List)
  open import Data.List.Relation.Unary.All using (All)
  open import Builtin
  open import Builtin.Signature using (args♯; fv)

  private variable
    n nf na : ℕ
    M N L : n ⊢

  NForces : Set
  NForces = ℕ

  NArgs : Set
  NArgs = ℕ

  data BApp : n ⊢ → NForces → NArgs → Set
  data Value : n ⊢ → Set where
    con : (t : TmCon) → Value {n} (con t)
    delay : (t : n ⊢) → Value (delay t)
    ƛ : (t : suc n ⊢) → Value (ƛ t)
    constr : (i : ℕ) (ts : List (n ⊢)) → All Value ts → Value (constr i ts)
    bApp : BApp M nf (suc na) → Value M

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

open Values
```


## Small-step reduction
```
iterApp : {n : ℕ} → n ⊢ → List (n ⊢) → n ⊢
iterApp x [] = x
iterApp x (v ∷ vs) = iterApp (x · v) vs

infix 5 _⟶_

private variable
  n m i : ℕ
  M N L V : n ⊢
  M' N' V' : n ⊢
  Ms Ns Vs : List (n ⊢)
  Ms' : List (n ⊢)
  b : Builtin
  c : TmCon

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

  β-·-ƛ :
      Value V
   →  -----------------
      ƛ M · V ⟶ M [ V ]

  β-·-builtin :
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

  ξ-constr :
      Any (_⟶ M') Ms
   →  -------------------------
      constr i Ms ⟶ constr i Ms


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
      All Value Vs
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
      Value V
   →  -----------------
      V · error ⟶ error

  E-force :
      -------------------
      force error ⟶ error

  E-constr :
      Any (_≡ error) Ms
   →  -------------------
      constr i Ms ⟶ error

  E-case-error :

      ---------------------
      case error Ms ⟶ error
```

## Determinism

```
open import Data.Maybe.Properties using (just-injective)
```

A term that can step is not a value.

```
⟶⇒¬Value : M ⟶ N → Value M → ∀{A : Set} → A
⟶⇒¬Value = {! !}
```

A partially applied builtin determines the amount of expected forces and arguments.

```
BApp-determinism :
 ∀  {nf na nf' na'}
 →  BApp M nf na
 →  BApp M nf' na'
 →  -------------------
    nf ≡ nf' × na ≡ na'
BApp-determinism = {! !}
```

Determinism states that a term can take at most one step.

```
determinism :
    M ⟶ N
 →  M ⟶ L
    -----
 →  N ≡ L
determinism (β-·-ƛ _)         (β-·-ƛ _)              = refl
determinism (β-·-ƛ _)         (β-·-builtin (() · _))
determinism (β-·-ƛ VM)        (ξ-·₂ _ M⟶)            = ⟶⇒¬Value M⟶ VM
determinism (β-·-ƛ (bApp ())) (E-·₂ _)

determinism (β-·-builtin _)        (β-·-builtin _) = refl
determinism (β-·-builtin (() · _)) (β-·-ƛ _)
determinism (β-·-builtin (B · _))  (ξ-·₁ M⟶) = ⟶⇒¬Value M⟶ (bApp B)
determinism (β-·-builtin (_ · V))  (ξ-·₂ x₁ N⟶) = ⟶⇒¬Value N⟶ V
determinism (β-·-builtin (B · _))  (E-·-builtin B')
  with BApp-determinism B B'
... | () , _
determinism (β-·-builtin (() · _)) E-·-con
determinism (β-·-builtin (() · _)) E-·-delay
determinism (β-·-builtin (() · _)) (E-·-constr _)
determinism (β-·-builtin (() · _)) E-·₁
determinism (β-·-builtin (_ · bApp ())) (E-·₂ _)

determinism β-force β-force = refl

determinism (β-case _ lookup?≡) (β-case _ lookup?≡')
  with just-injective (trans (sym lookup?≡) lookup?≡')
... | refl = refl
determinism (β-case Vs M) (ξ-case constr⟶) = ⟶⇒¬Value constr⟶ (constr _ _ Vs)
determinism (β-case Vs lookup?≡) (E-case lookup?≡')
  with trans (sym lookup?≡) lookup?≡'
... | ()

determinism (ξ-·₁ M⟶) (ξ-·₁ M⟶') = cong (_· _) (determinism M⟶ M⟶')
determinism (ξ-·₁ M⟶) (β-·-builtin (B · _)) = ⟶⇒¬Value M⟶ (bApp B)
determinism (ξ-·₁ M⟶) (ξ-·₂ VM _) = ⟶⇒¬Value M⟶ VM
determinism (ξ-·₁ M⟶) (E-·-builtin {n = suc n} B) = ⟶⇒¬Value M⟶ (bApp B)
determinism (ξ-·₁ M⟶) (E-·-constr Vs) = ⟶⇒¬Value M⟶ (constr _ _ Vs)
determinism (ξ-·₁ M⟶) (E-·₂ V) = ⟶⇒¬Value M⟶ V

determinism (ξ-·₂ _ M⟶) (ξ-·₂ _ M⟶') = cong (_ ·_) (determinism M⟶ M⟶')
determinism (ξ-·₂ x s) (β-·-ƛ x₁) = {! !}
determinism (ξ-·₂ x s) (β-·-builtin x₁) = {! !}
determinism (ξ-·₂ x s) (ξ-·₁ t) = {! !}
determinism (ξ-·₂ x s) (E-·-builtin x₁) = {! !}
determinism (ξ-·₂ x s) E-·-con = {! !}
determinism (ξ-·₂ x s) E-·-delay = {! !}
determinism (ξ-·₂ x s) (E-·-constr x₁) = {! !}
determinism (ξ-·₂ x s) E-·₁ = {! !}

determinism (ξ-force M⟶) (ξ-force M⟶') = cong force (determinism M⟶ M⟶')
determinism (ξ-force s) E-force-constr = {! !}
determinism (ξ-force s) (E-force-builtin x) = {! !}

determinism (ξ-case M⟶) (ξ-case M⟶') = cong (λ • → case • _) (determinism M⟶ M⟶')
determinism (ξ-case s) (β-case x x₁) = {! !}
determinism (ξ-case s) (E-case x) = {! !}
determinism (ξ-case s) (E-case-builtin x) = {! !}

determinism (ξ-constr x) (ξ-constr x₁) = refl
determinism (ξ-constr x) (E-constr x₁) = {! !}

determinism (E-case x) (β-case x₁ x₂) = {! !}
determinism (E-case x) (ξ-case t) = {! !}
determinism (E-case x) (E-case x₁) = {! !}

determinism E-force-con E-force-con = refl

determinism E-force-con (ξ-force t) = {! !}
determinism E-force-con (E-force-builtin x) = {! !}

determinism (E-·-builtin x) (β-·-builtin x₁) = {! !}
determinism (E-·-builtin x) (ξ-·₁ t) = {! !}
determinism (E-·-builtin x) (ξ-·₂ x₁ t) = {! !}
determinism (E-·-builtin x) (E-·-builtin x₁) = {! !}
determinism (E-·-builtin x) (E-·₂ x₁) = {! !}

determinism (E-force-builtin x) (ξ-force t) = {! !}
determinism (E-force-builtin x) (E-force-builtin x₁) = {! !}

determinism (E-·-builtin x) (β-·-ƛ x₁) = {! !}
determinism (E-·-builtin x) E-·-con = {! !}
determinism (E-·-builtin x) E-·-delay = {! !}
determinism (E-·-builtin x) (E-·-constr x₁) = {! !}
determinism (E-·-builtin x) E-·₁ = {! !}

determinism E-·-con (β-·-builtin x) = {! !}
determinism E-·-con (ξ-·₂ x t) = {! !}
determinism E-·-con E-·-con = {! !}
determinism E-·-con (E-·₂ x) = {! !}

determinism E-·-delay (β-·-builtin x) = {! !}
determinism E-·-delay (ξ-·₂ x t) = {! !}
determinism E-·-delay E-·-delay = {! !}
determinism E-·-delay (E-·₂ x) = {! !}

determinism (E-·-constr Vs) (β-·-builtin x) = {! !}
determinism (E-·-constr Vs) (ξ-·₁ t) = {! !}
determinism (E-·-constr Vs) (ξ-·₂ x t) = {! !}
determinism (E-·-constr Vs) (E-·-constr x) = {! !}
determinism (E-·-constr Vs) (E-·₂ x) = {! !}

determinism E-case-ƛ E-case-ƛ = refl

determinism E-case-delay E-case-delay = refl

determinism E-case-con E-case-con = refl

determinism (E-case-builtin x) (ξ-case t) = {! !}
determinism (E-case-builtin x) (E-case-builtin x₁) = {! !}

determinism E-·₁ (β-·-builtin x) = {! !}
determinism E-·₁ (ξ-·₂ x t) = {! !}
determinism E-·₁ E-·₁ = {! !}
determinism E-·₁ (E-·₂ x) = {! !}

determinism (E-·₂ x) (β-·-ƛ x₁) = {! !}
determinism (E-·₂ x) (β-·-builtin x₁) = {! !}
determinism (E-·₂ x) (ξ-·₁ t) = {! !}
determinism (E-·₂ x) (E-·-builtin x₁) = {! !}
determinism (E-·₂ x) E-·-con = {! !}
determinism (E-·₂ x) E-·-delay = {! !}
determinism (E-·₂ x) (E-·-constr x₁) = {! !}
determinism (E-·₂ x) E-·₁ = {! !}
determinism (E-·₂ x) (E-·₂ x₁) = {! !}

determinism E-force E-force = refl

determinism E-force-constr (ξ-force t) = {! !}
determinism E-force-constr E-force-constr = {! !}

determinism (E-constr x) (ξ-constr x₁) = {! !}
determinism (E-constr x) (E-constr x₁) = {! !}

determinism E-case-error E-case-error = refl
```



## Multi-step relation

```
infix 5 _⟶*_
infixr 5 _⨾_

data _⟶*_ : 0 ⊢ → 0 ⊢ → Set where
  refl :
      ------
      M ⟶* M

  _⨾_ :
      M ⟶ L
   →  L ⟶* N
      ------
   →  M ⟶* N
```

The mult-step relation is transitive.

```
⟶*-trans :
    M ⟶* L
 →  L ⟶* N
    ------
 →  M ⟶* N
⟶*-trans refl M→*N = M→*N
⟶*-trans (M→L ⨾ L→*N) refl = M→L ⨾ L→*N
⟶*-trans (M→Q ⨾ Q→*L) (L→R ⨾ R→*N) = M→Q ⨾ (⟶*-trans Q→*L (L→R ⨾ R→*N))
```

## Progress
```
data Progress : 0 ⊢ → Set where
  step :
      M ⟶ N
   →  ----------
      Progress M

  done :
      Value V
   →  ----------
      Progress V

  fail :

      --------------
      Progress error
```

Progress* for lists of terms means: there is either a term that can step, or all terms
are values, or one of the terms is an error.

```
-- TODO: step and fail may be both applicable! How to exclude this?
-- something like: first non-value subterm is error/steppable
data Progress* : List (0 ⊢) → Set where
  step :
      Any (_⟶ N) Ms
   →  ------------
      Progress* Ms

  done :
      All Value Vs
   →  ------------
      Progress* Vs

  fail :
      Any (_≡ error) Ms
   →  -----------------
      Progress* Ms
```

```
progress : (M : 0 ⊢) → Progress M
progress* : (Ms : List (0 ⊢)) → Progress* Ms

progress* [] = done []
progress* (M ∷ Ms)
  with progress M | progress* Ms
...  | step M⟶N   | _            = step (here M⟶N)
...  | done _     | step Ms⟶Ns   = step (there Ms⟶Ns)
...  | done V     | done Vs      = done (V ∷ Vs)
...  | done M     | fail Ms      = fail (there Ms)
...  | fail       | ps           = fail (here refl)

progress (ƛ M) = done (ƛ M)

progress (M · N)
  with progress M             | progress N
...  | step M⟶M'              | _          = step (ξ-·₁ M⟶M')
...  | fail                   | _          = step (E-·₁)
...  | done V                 | step N⟶*N' = step (ξ-·₂ V N⟶*N')
...  | done V                 | fail       = step (E-·₂ V)
...  | done (bApp {nf = 0} {na = 0} B)
                              | done W     = step (β-·-builtin (B · W))
...  | done (bApp {nf = 0} {na = suc _} B)
                              | done W     = done (bApp (B · W))
...  | done (bApp {nf = suc nf} B)
                              | done W     = step (E-·-builtin B)
...  | done (ƛ M)             | done W     = step (β-·-ƛ W)
...  | done (con c)           | done W     = step E-·-con
...  | done (constr i Ms Vs)  | done W     = step (E-·-constr Vs)
...  | done (delay M)         | done W     = step E-·-delay

progress (force M)
  with progress M
... | step M⟶M'                  = step (ξ-force M⟶M')
... | done (delay t)             = step β-force
... | done (bApp {nf = 0} B)     = step (E-force-builtin B)
... | done (bApp {nf = suc _} B) = done (bApp (force B))
... | fail                       = step E-force
... | done (con _)               = step E-force-con
... | done (ƛ _)                 = step E-force-ƛ
... | done (constr _ _ _)        = step E-force-constr

progress (delay M) = done (delay M)

progress (con k) = done (con k)

progress (constr i Ms)
  with progress* Ms
... | step any = step (ξ-constr any)
... | done all = done (constr _ _ all)
... | fail any = step (E-constr any)

progress (case M Ms)
  with progress M
... | step M⟶*M'     = step (ξ-case M⟶*M')
... | fail           = step E-case-error
... | done (con t)   = step E-case-con
... | done (delay t) = step E-case-delay
... | done (ƛ t)     = step E-case-ƛ
... | done (bApp B)  = step (E-case-builtin B)
... | done (constr i Ns Vs)
  with lookup? i Ms in lookup?≡
... | just _  = step (β-case Vs lookup?≡)
... | nothing = step (E-case lookup?≡)

progress (builtin b) = done (bApp (builtin b))

progress error = fail
```

## Confluence

```
confluence :
      M ⟶* N
   →  M ⟶* L
   →  ∃ λ R → N ⟶* R × L ⟶* R
confluence refl refl = _ , refl , refl
confluence refl M⟶*L@(_ ⨾ _) = _ , M⟶*L , refl
confluence M⟶*N@(_ ⨾ _) refl = _ , refl , M⟶*N
confluence (M⟶Q ⨾ Q⟶*N) (M⟶S ⨾ S⟶*L)
  with determinism M⟶Q M⟶S
... | refl = confluence Q⟶*N S⟶*L
```

## Reduction Equivalence

Relate two closed terms if they reduce to a common term.

```
infix 5 _~ᵣ_

data _~ᵣ_ : 0 ⊢ → 0 ⊢ → Set where
  reduce :
      M ⟶* L
   →  N ⟶* L
      ------
   →  M ~ᵣ N
```

Reduction equivalence is an equivalence relation.

```
refl-~ᵣ :
    ------
    M ~ᵣ M
refl-~ᵣ = reduce refl refl

sym-~ᵣ :
    M ~ᵣ N
 →  ------
    N ~ᵣ M
sym-~ᵣ (reduce P Q) = reduce Q P

trans-~ᵣ :
    M ~ᵣ L
 →  L ~ᵣ N
    ------
 →  M ~ᵣ N
trans-~ᵣ (reduce M⟶*R L⟶*R) (reduce L⟶*Q N⟶*Q)
  with confluence L⟶*R L⟶*Q
... | P , R⟶*P , Q⟶*P
  = reduce (⟶*-trans M⟶*R R⟶*P) (⟶*-trans N⟶*Q Q⟶*P)
```

Single-step and multi-step reduction are contained in reduction equivalence.

```
⟶-~ᵣ :
    M ⟶ N
 →  ------
    M ~ᵣ N
⟶-~ᵣ M⟶N = reduce (M⟶N ⨾ refl) refl

reduce-~ᵣ :
    M ⟶* N
 →  ------
    M ~ᵣ N
reduce-~ᵣ refl = refl-~ᵣ
reduce-~ᵣ (M⟶L ⨾ L⟶*N) = trans-~ᵣ (⟶-~ᵣ M⟶L) (reduce-~ᵣ L⟶*N)
```

## Examples
```
open import RawU using (tag2TyTag; tmCon)
open import Data.Nat using (ℕ)
open import Agda.Builtin.Int using (Int)

integer : RawU.TyTag
integer = tag2TyTag RawU.integer

con-integer : {n : ℕ} → ℕ → n ⊢
con-integer n = (con (tmCon integer (Int.pos n)))

_ : ƛ (` zero) · con-integer 42 ⟶ con-integer 42
_ = β-·-ƛ (con _)

_ : ƛ (` zero) · con-integer 42 ⟶* con-integer 42
_ = β-·-ƛ (con _) ⨾ refl

_ : ƛ (` zero) · con-integer 42 ~ᵣ con-integer 42
_ = reduce (β-·-ƛ (con _) ⨾ refl) refl

_ :
    (ƛ (ƛ ((` (suc zero)) · (` zero))))
      · ƛ (` zero)
      · con-integer 42
  ⟶*
    con-integer 42
_ = ξ-·₁ (β-·-ƛ (ƛ _))
  ⨾ β-·-ƛ (con _)
  ⨾ β-·-ƛ (con _)
  ⨾ refl
```

Function application is strict, so an unused `error` argument results in `error`.

```
_ : (ƛ (ƛ (` (suc zero)))) · con-integer 42 · error ⟶* error
_ = ξ-·₁ (β-·-ƛ (con _))
  ⨾ E-·₂ (ƛ _)
  ⨾ refl
```

TODO: When we have semantics for built-in functions

```
-- (\x. \y. x - y) 3 2 ==>  1
M₁ : 0 ⊢
M₁ = (ƛ (ƛ (builtin subtractInteger · ` (suc zero) · ` zero))) · con-integer 3 · con-integer 2
  where open Builtin.Builtin

--_ : M₁ ~ᵣ con-integer 1
--_ = reduce (step (ξ-·₁ (β con)) (step (ξ-·₁ {!!}) refl)) (step (ξ-·₁ (β con)) (step (β con) {!!}))
```
