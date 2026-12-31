```
module Untyped.Reduction.Properties where

open import Data.Nat using (ℕ; suc; zero)
open import Data.List using (List; _∷_; [])
open import Data.List.Relation.Unary.All using (All; _∷_; [])
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Product using (∃; _,_; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong)
open import Relation.Nullary using (¬_)
open import Data.Empty using (⊥-elim)

open import Untyped using (_⊢)
open _⊢
open import Untyped.Reduction
open import Untyped.Semantics.Value
open import Untyped.CEK using (lookup?)
open Value
open BApp

private variable
  n m i : ℕ
  M N L V W : n ⊢
  Ms Ns Vs : List (n ⊢)
```

## Progress

### Progress for a term

A term can either step, be a value or be an error.

```
data Progress : 0 ⊢ → Set where
  step :
      M —→ N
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

### Progress for lists of terms

Fail* states that the first non-value term in the list is an error. If so, a constr will step to `error`.

```
data Fail* : List (0 ⊢) → Set where
  here :

      --------------
      Fail* (error ∷ Ms)

  there :
      Value V
   →  Fail* Ms
   →  --------------
      Fail* (V ∷ Ms)

Fail*-constr : Fail* Ms → (constr i Ms —→ error)
Fail*-constr here = E-constr-here
Fail*-constr (there VM FMs) = E-constr-there VM (Fail*-constr FMs)
```

Step* states that the first non-value term is a steppable term. If so, a constr will step to some other constr term.
```
data Step* : List (0 ⊢) → Set where
  here :
      M —→ N
   →  --------------
      Step* (M ∷ Ms)

  there :
      Value V
   →  Step* Ms
   →  --------------
      Step* (V ∷ Ms)

Step*-constr : Step* Ms → ∃ λ Ms' → constr i Ms —→ constr i Ms'
Step*-constr (here M—→M') = _ , ξ-constr-here M—→M'
Step*-constr (there VM SMs)
  with Step*-constr SMs
... | _ , constr—→ = _ , ξ-constr-there VM constr—→
```

Progress* for a list of terms means: all terms are values, or the first
non-value term can (`Step*`), or or the first non-value term is an error
(Error*). Hence, if a `Ms` can make `Progress*`, then `constr i Ms` can make
`Progress`.

```
data Progress* : List (0 ⊢) → Set where
  done :
      All Value Vs
   →  -------------
      Progress* Vs

  fail :
      Fail* Ms
   →  ------------
      Progress* Ms

  step :
      Step* Ms
   →  ------------
      Progress* Ms

progress-constr : Progress* Ms → Progress (constr i Ms)
progress-constr (done VMs) = done (constr _ _ VMs)
progress-constr (fail EMs) = step (Fail*-constr EMs)
progress-constr (step SMs)
  with Step*-constr SMs
... | _ , constr—→ = step constr—→
```

Each term can make `Progress`, and any list of terms can make `Progress*`.

```
progress : (M : 0 ⊢) → Progress M
progress* : (Ms : List (0 ⊢)) → Progress* Ms

progress* [] = done []
progress* (M ∷ Ms)
  with progress M
...  | step M—→N   = step (here M—→N)
...  | fail       = fail here
...  | done VM
  with progress* Ms
... | done VMs = done (VM ∷ VMs)
... | fail EMs = fail (there VM EMs)
... | step SMs = step (there VM SMs)

progress (ƛ M) = done (ƛ M)

progress (M · N)
  with progress M             | progress N
...  | step M—→M'              | _          = step (ξ-·₁ M—→M')
...  | fail                   | _          = step (E-·₁)
...  | done V                 | step N—→*N' = step (ξ-·₂ V N—→*N')
...  | done V                 | fail       = step (E-·₂ V)
...  | done (bApp {nf = 0} {na = 0} B)
                              | done W     = step (β-builtin (B · W))
...  | done (bApp {nf = 0} {na = suc _} B)
                              | done W     = done (bApp (B · W))
...  | done (bApp {nf = suc nf} B)
                              | done W     = step (E-·-builtin B)
...  | done (ƛ M)             | done W     = step (β-ƛ W)
...  | done (con c)           | done W     = step E-·-con
...  | done (constr i Ms Vs)  | done W     = step (E-·-constr Vs)
...  | done (delay M)         | done W     = step E-·-delay

progress (force M)
  with progress M
... | step M—→M'                  = step (ξ-force M—→M')
... | done (delay t)             = step β-force
... | done (bApp {nf = 0} B)     = step (E-force-builtin B)
... | done (bApp {nf = suc _} B) = done (bApp (force B))
... | fail                       = step E-force
... | done (con _)               = step E-force-con
... | done (ƛ _)                 = step E-force-ƛ
... | done (constr _ _ _)        = step E-force-constr

progress (delay M) = done (delay M)

progress (con k) = done (con k)

progress (constr i Ms) = progress-constr (progress* Ms)

progress (case M Ms)
  with progress M
... | step M—→*M'     = step (ξ-case M—→*M')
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

## Determinism

TODO: prove determinism. This has many cases, so it may be good to prove this on
a version with reduction contexts/frames and use a lemma.

A term that can step is not a value.

```
postulate
  —→⇒¬Value : M —→ N → ¬ (Value M)
```

A partially applied builtin determines the amount of expected forces and arguments.

```
postulate
  BApp-determinism :
    ∀  {nf na nf' na'}
    →  BApp M nf na
    →  BApp M nf' na'
    →  -------------------
       nf ≡ nf' × na ≡ na'
```

Determinism states that a term can take at most one step.

```
determinism :
    M —→ N
 →  M —→ L
    -----
 →  N ≡ L
determinism (β-ƛ _)         (β-ƛ _)              = refl
determinism (β-ƛ _)         (β-builtin (() · _))
determinism (β-ƛ VM)        (ξ-·₂ _ M—→)            = ⊥-elim (—→⇒¬Value M—→ VM)
determinism (β-ƛ (bApp ())) (E-·₂ _)

determinism (β-builtin _)        (β-builtin _) = refl
determinism (β-builtin (() · _)) (β-ƛ _)
determinism (β-builtin (B · _))  (ξ-·₁ M—→) = ?
determinism (β-builtin (_ · V))  (ξ-·₂ x₁ N—→) = ?
determinism (β-builtin (B · _))  (E-·-builtin B')
  with BApp-determinism B B'
... | () , _
determinism (β-builtin (() · _)) E-·-con
determinism (β-builtin (() · _)) E-·-delay
determinism (β-builtin (() · _)) (E-·-constr _)
determinism (β-builtin (() · _)) E-·₁
determinism (β-builtin (_ · bApp ())) (E-·₂ _)

determinism β-force β-force = refl

determinism (β-case _ lookup?≡) (β-case _ lookup?≡')
  with just-injective (trans (sym lookup?≡) lookup?≡')
... | refl = refl
determinism (β-case Vs M) (ξ-case constr—→) = ?
determinism (β-case Vs lookup?≡) (E-case lookup?≡')
  with trans (sym lookup?≡) lookup?≡'
... | ()

determinism (ξ-·₁ M—→) (ξ-·₁ M—→') = cong (_· _) (determinism M—→ M—→')
determinism (ξ-·₁ M—→) (β-builtin (B · _)) = ?
determinism (ξ-·₁ M—→) (ξ-·₂ VM _) = ?
determinism (ξ-·₁ M—→) (E-·-builtin {n = suc n} B) = ?
determinism (ξ-·₁ M—→) (E-·-constr Vs) = ?
determinism (ξ-·₁ M—→) (E-·₂ V) = ?

determinism (ξ-·₂ _ M—→) (ξ-·₂ _ M—→') = cong (_ ·_) (determinism M—→ M—→')
determinism (ξ-·₂ x s) (β-ƛ x₁) = {! !}
determinism (ξ-·₂ x s) (β-builtin x₁) = {! !}
determinism (ξ-·₂ x s) (ξ-·₁ t) = {! !}
determinism (ξ-·₂ x s) (E-·-builtin x₁) = {! !}
determinism (ξ-·₂ x s) E-·-con = {! !}
determinism (ξ-·₂ x s) E-·-delay = {! !}
determinism (ξ-·₂ x s) (E-·-constr x₁) = {! !}
determinism (ξ-·₂ x s) E-·₁ = {! !}

determinism (ξ-force M—→) (ξ-force M—→') = cong force (determinism M—→ M—→')
determinism (ξ-force s) E-force-constr = {! !}
determinism (ξ-force s) (E-force-builtin x) = {! !}

determinism (ξ-case M—→) (ξ-case M—→') = cong (λ • → case • _) (determinism M—→ M—→')
determinism (ξ-case s) (β-case x x₁) = {! !}
determinism (ξ-case s) (E-case x) = {! !}
determinism (ξ-case s) (E-case-builtin x) = {! !}

determinism (ξ-constr-here x) s = ?
determinism (ξ-constr-there x VM) s = ?

determinism (E-case x) (β-case x₁ x₂) = {! !}
determinism (E-case x) (ξ-case t) = {! !}
determinism (E-case x) (E-case x₁) = {! !}

determinism E-force-con E-force-con = refl

determinism E-force-con (ξ-force t) = {! !}
determinism E-force-con (E-force-builtin x) = {! !}

determinism (E-·-builtin x) (β-builtin x₁) = {! !}
determinism (E-·-builtin x) (ξ-·₁ t) = {! !}
determinism (E-·-builtin x) (ξ-·₂ x₁ t) = {! !}
determinism (E-·-builtin x) (E-·-builtin x₁) = {! !}
determinism (E-·-builtin x) (E-·₂ x₁) = {! !}

determinism (E-force-builtin x) (ξ-force t) = {! !}
determinism (E-force-builtin x) (E-force-builtin x₁) = {! !}

determinism (E-·-builtin x) (β-ƛ x₁) = {! !}
determinism (E-·-builtin x) E-·-con = {! !}
determinism (E-·-builtin x) E-·-delay = {! !}
determinism (E-·-builtin x) (E-·-constr x₁) = {! !}
determinism (E-·-builtin x) E-·₁ = {! !}

determinism E-·-con (β-builtin x) = {! !}
determinism E-·-con (ξ-·₂ x t) = {! !}
determinism E-·-con E-·-con = {! !}
determinism E-·-con (E-·₂ x) = {! !}

determinism E-·-delay (β-builtin x) = {! !}
determinism E-·-delay (ξ-·₂ x t) = {! !}
determinism E-·-delay E-·-delay = {! !}
determinism E-·-delay (E-·₂ x) = {! !}

determinism (E-·-constr Vs) (β-builtin x) = {! !}
determinism (E-·-constr Vs) (ξ-·₁ t) = {! !}
determinism (E-·-constr Vs) (ξ-·₂ x t) = {! !}
determinism (E-·-constr Vs) (E-·-constr x) = {! !}
determinism (E-·-constr Vs) (E-·₂ x) = {! !}

determinism E-case-ƛ E-case-ƛ = refl

determinism E-case-delay E-case-delay = refl

determinism E-case-con E-case-con = refl

determinism (E-case-builtin x) (ξ-case t) = {! !}
determinism (E-case-builtin x) (E-case-builtin x₁) = {! !}

determinism E-·₁ (β-builtin x) = {! !}
determinism E-·₁ (ξ-·₂ x t) = {! !}
determinism E-·₁ E-·₁ = {! !}
determinism E-·₁ (E-·₂ x) = {! !}

determinism (E-·₂ x) (β-ƛ x₁) = {! !}
determinism (E-·₂ x) (β-builtin x₁) = {! !}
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

determinism (E-constr-here) s = {! !}
determinism (E-constr-there x VM) s = {! !}

determinism E-case-error E-case-error = refl

```


## Confluence

Two terms are reduction-equivalent if they reduce to a common term.

```
infix 5 _~ᵣ_

data _~ᵣ_ : 0 ⊢ → 0 ⊢ → Set where
  reduce :
      M —→* L
   →  N —→* L
      ------
   →  M ~ᵣ N
```

The confluence property follows from determinism.

```
confluence :
      M —→* N
   →  M —→* L
   →  N ~ᵣ L
confluence [] [] = reduce [] []
confluence [] M—→*L@(_ ∷ _) = reduce M—→*L []
confluence M—→*N@(_ ∷ _) [] = reduce [] M—→*N
confluence (M—→Q ∷ Q—→*N) (M—→S ∷ S—→*L)
  with determinism M—→Q M—→S
... | refl = confluence Q—→*N S—→*L
```

Reduction equivalence is an equivalence relation.

```
refl-~ᵣ :
    ------
    M ~ᵣ M
refl-~ᵣ = reduce [] []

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
trans-~ᵣ (reduce M—→*R L—→*R) (reduce L—→*Q N—→*Q)
  with confluence L—→*R L—→*Q
... | reduce R—→*P Q—→*P
  = reduce (—→*-trans M—→*R R—→*P) (—→*-trans N—→*Q Q—→*P)
```

Single-step and multi-step reduction are contained in reduction equivalence.

```
—→-~ᵣ :
    M —→ N
 →  ------
    M ~ᵣ N
—→-~ᵣ M—→N = reduce (M—→N ∷ []) []

—→*-~ᵣ :
    M —→* N
 →  ------
    M ~ᵣ N
—→*-~ᵣ [] = refl-~ᵣ
—→*-~ᵣ (M—→L ∷ L—→*N) = trans-~ᵣ (—→-~ᵣ M—→L) (—→*-~ᵣ L—→*N)
```

## Examples
```
open import RawU using (tag2TyTag; tmCon)
open import Data.Nat using (ℕ)
open import Agda.Builtin.Int using (Int)
open import Data.Fin using (Fin; zero; suc)

integer : RawU.TyTag
integer = tag2TyTag RawU.integer

con-integer : {n : ℕ} → ℕ → n ⊢
con-integer n = (con (tmCon integer (Int.pos n)))

_ : ƛ (` zero) · con-integer 42 —→ con-integer 42
_ = β-ƛ (con _)

_ : ƛ (` zero) · con-integer 42 —→* con-integer 42
_ = β-ƛ (con _) ∷ []

_ : ƛ (` zero) · con-integer 42 ~ᵣ con-integer 42
_ = reduce (β-ƛ (con _) ∷ []) []

_ :
    (ƛ (ƛ ((` (suc zero)) · (` zero))))
      · ƛ (` zero)
      · con-integer 42
  —→*
    con-integer 42
_ = ξ-·₁ (β-ƛ (ƛ _))
  ∷ β-ƛ (con _)
  ∷ β-ƛ (con _)
  ∷ []
```

Function application is strict, so an unused `error` argument results in `error`.

```
_ : (ƛ (ƛ (` (suc zero)))) · con-integer 42 · error —→* error
_ = ξ-·₁ (β-ƛ (con _))
  ∷ E-·₂ (ƛ _)
  ∷ []
```

TODO: When we have semantics for built-in functions

```
-- (\x. \y. x - y) 3 2 ==>  1
M₁ : 0 ⊢
M₁ = (ƛ (ƛ (builtin subtractInteger · ` (suc zero) · ` zero))) · con-integer 3 · con-integer 2
  where
    open import Builtin using (subtractInteger)

--_ : M₁ ~ᵣ con-integer 1
--_ = reduce (step (ξ-·₁ (β con)) (step (ξ-·₁ {!!}) refl)) (step (ξ-·₁ (β con)) (step (β con) {!!}))
```

