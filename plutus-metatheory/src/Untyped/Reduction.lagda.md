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
open import Data.List.Relation.Unary.All using (All; map; _∷_; [])
open import Data.List.Relation.Unary.Any using (Any; here; there)
import Relation.Binary.PropositionalEquality as Eq using (subst; trans; sym)
open import Relation.Nullary using (yes;no)
```
## Saturation

Builtins have a defined arity, and then reduce once this is satisfied.
```
data Arity : Set where
  no-builtin : Arity
  want : ℕ → ℕ → Arity

want-injective₀ : {a₀ a₁ b₀ b₁ : ℕ} → want a₀ a₁ ≡ want b₀ b₁ → a₀ ≡ b₀
want-injective₀ refl = refl

want-injective₁ : {a₀ a₁ b₀ b₁ : ℕ} → want a₀ a₁ ≡ want b₀ b₁ → a₁ ≡ b₁
want-injective₁ refl = refl

postulate
  interleave-error : ∀ {A : Set} → A

sat : {n : ℕ} → n ⊢ → Arity
sat (` x) = no-builtin
sat (ƛ t) = no-builtin
sat (t · t₁) with sat t
... | no-builtin = no-builtin
... | want (suc a₀) a₁ = interleave-error -- This reduces to error
... | want zero (suc a₁) = want zero a₁
... | want zero zero = want zero zero -- This should reduce lower down the tree...
sat (force t) with sat t
... | no-builtin = no-builtin
... | want zero zero = interleave-error  -- This reduces to error
... | want (suc a₀) a₁ = want a₀ a₁
... | want zero (suc a₁) = interleave-error -- This reduces to error
sat (delay t) = no-builtin
sat (con x) = no-builtin
sat (constr i xs) = no-builtin
sat (case t ts) = no-builtin
sat (builtin b) = want (arity₀ b) (arity b)
sat error = no-builtin

sat-app-step : {n : ℕ} {a₁ : ℕ} {t t₁ : n ⊢} → sat t ≡ want zero (suc a₁) → sat (t · t₁) ≡ want zero a₁
sat-app-step {t = t} sat-t with sat t
sat-app-step {t = t} sat-t | want zero (suc x₁) = cong (want zero) (suc-injective (want-injective₁ sat-t))

sat-force-step : {n : ℕ} {a₀ a₁ : ℕ} {t : n ⊢} → sat t ≡ want (suc a₀) a₁ → sat (force t) ≡ want a₀ a₁
sat-force-step {t = t} sat-t with sat t
sat-force-step {t = t} refl | want (suc a₀) a₁ = refl

nat-threshold : {a b : ℕ} → a < b → b ≤ (suc a) → b ≡ (suc a)
nat-threshold {zero} {suc zero} a<b b≤sa = refl
nat-threshold {zero} {suc (suc b)} a<b (Data.Nat.s≤s ())
nat-threshold {suc a} {suc b} (Data.Nat.s≤s a<b) (Data.Nat.s≤s b≤sa) = cong suc (nat-threshold a<b b≤sa)

```
## Values
```
variable
  n m i : ℕ

data Value : 0 ⊢ → Set where
  delay : {a : 0 ⊢} → Value (delay a)
  ƛ : {a : (suc 0) ⊢ } → Value (ƛ a)
  con : {n : TmCon} → Value (con n)
  builtin : {b : Builtin} → Value (builtin b)

  -- To be a Value, a term needs to be still unsaturated
  -- after it has been force'd or had something applied
  -- hence, unsat-builtin₀ and unsat-builtin₁ have
  -- (suc (suc _)) requirements.
  unsat₀ : {t : 0 ⊢} {a₀ a₁ : ℕ}
            → sat t ≡ want (suc (suc a₀)) a₁
            → Value t
            → Value (force t)

  -- unsat-builtin₀₋₁ handles the case where
  -- we consume the last type argument but
  -- still have some unsaturated term args.
  unsat₀₋₁ : {t : 0 ⊢} {a₁ : ℕ}
            → sat t ≡ want (suc zero) (suc a₁)
            → Value t
            → Value (force t)

  unsat₁ : {t t₁ : 0 ⊢} {a₁ : ℕ}
            → sat t ≡ want zero (suc (suc a₁))
            → Value t
            → Value t₁
            → Value (t · t₁)

  constr : {vs : List (0 ⊢)} {n : ℕ} → All Value vs → Value (constr n vs)

value-constr-recurse : {i : ℕ} {vs : List (0 ⊢)} → Value (constr i vs) → All Value vs
value-constr-recurse (constr All.[]) = All.[]
value-constr-recurse (constr (px All.∷ x)) = px All.∷ x

```
## Small-step reduction
```

iterApp : {n : ℕ} → n ⊢ → List (n ⊢) → n ⊢
iterApp x [] = x
iterApp x (v ∷ vs) = iterApp (x · v) vs

-- FIXME: This can use the function from CEK but
-- it will require building the correct BApp type...
postulate
  reduceBuiltin : n ⊢ → n ⊢

infix 5 _⟶_

private variable
  M N L V : n ⊢
  M' N' V' : n ⊢
  Ms Ns Vs : List (n ⊢)
  Ms' : List (n ⊢)
  b : Builtin
  c : TmCon

data _⟶_ : 0 ⊢ → 0 ⊢ → Set where
  -- Reduction rules

  β-·-ƛ :
      Value V
   →  -----------------
      ƛ M · V ⟶ M [ V ]

  β-·-builtin :
      sat (M · N) ≡ want zero zero
   →  -------------------------------
      M · N ⟶ reduceBuiltin (M · N)

  -- TODO: the spec has another rule for a built-in application that doesn't make
  -- progress. It will be removed:
  -- (https://github.com/IntersectMBO/plutus-private/issues/2439)

  β-force :

      -------------------
      force (delay M) ⟶ M

  -- TODO: the spec has a rule for a partially applied built-in that forces, but
  -- it's wrong
  -- https://github.com/IntersectMBO/plutus-private/issues/2439

  β-force-builtin :
      sat (force M) ≡ want zero zero
   →  -----------------------------------
      (force M) ⟶ reduceBuiltin (force M)

  β-case :
      lookup? i Ms ≡ just M
   →  ------------------------------------
      case (constr i Vs) Ms ⟶ iterApp M Vs


  -- TODO: add casing on constants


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

  ξ-constr-head :
      M ⟶ M'
   →  --------------------------------------
      constr i (M ∷ Ms) ⟶ constr i (M' ∷ Ms)

  ξ-constr-tail :
      constr i Ms ⟶ constr i Ms'
   →  --------------------------------------
      constr i (M ∷ Ms) ⟶ constr i (M ∷ Ms')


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

  -- TODO: this should probably want (suc n) term arguments (if n = 0 this does
  -- not have to be an error)
  E-force-builtin :
      sat M ≡ want zero n
   →  -------------------
      force M ⟶ error

  E-·-builtin :
      sat M ≡ want (suc m) n
   →  ----------------------
      M · N ⟶ error

  E-·-con :

      -------------------
      con c · M ⟶ error

  E-·-delay :
      ---------------------
      delay M · N ⟶ error

  E-·-constr :
      -------------------------
      constr i Ms · N ⟶ error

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

      ---------------------------
      case (builtin b) Ms ⟶ error

  E-case-unsat₀ :
      sat M ≡ want (suc m) n
   →  ----------------------
      case M Ms ⟶ error

  E-case-unsat₁ :
      sat M ≡ want zero (suc m)
   →  -------------------------
      case M Ms ⟶ error



  -- error rules (propagation)

  E-·₁ :
      -----------------
      error · N ⟶ error

  -- TODO: should probably have Value V
  E-·₂ :
      -----------------
      V · error ⟶ error

  E-force :
      -------------------
      force error ⟶ error

  E-constr-head :

      -----------------------------
      constr i (error ∷ Ms) ⟶ error

  E-constr-tail :
      constr i Ms ⟶ error
   →  -------------------------
      constr i (M ∷ Ms) ⟶ error

  E-case-error :

      ---------------------
      case error Ms ⟶ error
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
trans :
    M ⟶* L
 →  L ⟶* N
    ------
 →  M ⟶* N
trans refl M→*N = M→*N
trans (M→L ⨾ L→*N) refl = M→L ⨾ L→*N
trans (M→Q ⨾ Q→*L) (L→R ⨾ R→*N) = M→Q ⨾ (trans Q→*L (L→R ⨾ R→*N))
```

## Semantics of values

Irreducible terms cannot take a step:

```
irred : 0 ⊢ → Set
irred M = ∀{N} → ¬ (M ⟶ N)
```

Defining `irred` like this, rather than `irred M = ¬ ∃ (λ N → M ⟶ N)` leverages
implicit parameters and makes proofs a bit shorter.

```
value : 0 ⊢ → Set
value M = irred M × ¬ (M ≡ error)
```

A short lemma about constructors:

```
irred-constr :
    All value Ms
  → irred (constr i Ms)
irred-constr ((irred-M , ¬err) ∷ vs) constr⟶ with constr⟶
... | ξ-constr-head step₁ = irred-M step₁
... | ξ-constr-tail step₁ = irred-constr vs step₁
... | E-constr-head = ¬err refl
... | E-constr-tail step₁ = irred-constr vs step₁
```

Unproven lemma about unsaturated built-ins. This will probably change once we have
a better definitions unsaturated built-ins.

First we capture the current definition of unsaturated terms, which is a bit
awkward (it uses `Value` for the sub-expression that can only be an unsaturated
built-in) and incomplete (it disallows interleaving forces and applications):

```
data unsaturated : 0 ⊢ → Set where
  arg-arg :
    ∀ {M N y}
    → sat M ≡ want 0 (suc (suc y))
    → Value M
    → Value N
    → unsaturated (M · N)

  force-force-args :
    ∀ {M x y}
    → sat M ≡ want (suc (suc x)) y
    → Value M
    → unsaturated (force M)

  force-args :
    ∀ {M y}
    → sat M ≡ want 1 (suc y)
    → Value M
    → unsaturated (force M)
```

Then we assume that any such unsaturated built-in is irreducible.

```
postulate
  irred-unsaturated :
    ∀ {M}
    → unsaturated M
    → irred M
```

Any syntactic value is also semantically a value:

```
V-v : Value M → value M
V-v* : All Value Ms → All value Ms
V-v delay            = (λ ()) , λ ()
V-v ƛ                = (λ ()) , λ ()
V-v con              = (λ ()) , λ ()
V-v (constr vs)      = irred-constr (V-v* vs) , λ ()

V-v builtin          = (λ ()) , λ ()
V-v (unsat₀ wants val-M)    = irred-unsaturated (force-force-args wants val-M) , λ ()
V-v (unsat₀₋₁ wants val-M)  = irred-unsaturated (force-args wants val-M) , λ ()
V-v (unsat₁ wants val-M val-N) = irred-unsaturated (arg-arg wants val-M val-N) , λ ()

V-v* [] = []
V-v* (px ∷ xs) = V-v px ∷ V-v* xs
```

The other direction should hold too

```
postulate
  value-Value : ∀ {M : 0 ⊢} → value M → Value M

{-
value-¬⟶ : ∀ {n : ℕ}{M : n ⊢} → Value M → ¬ (∃[ N ] ( M ⟶ N ))
value-¬⟶ {M = M} delay = λ ()
value-¬⟶ {M = M} ƛ = λ ()
value-¬⟶ {M = M} con = λ ()
value-¬⟶ {M = M} builtin = λ ()
value-¬⟶ {M = M} (unsat₀ x v) = {!!}
value-¬⟶ {M = M} (unsat₀₋₁ x v) = {!!}
value-¬⟶ {M = M} (unsat₁ x v₁ v₂) = {!!}
value-¬⟶ {M = M} (constr x) = {!!}
value-¬⟶ {M = M} error = λ ()

⟶-¬value : ∀ {n : ℕ}{M N : n ⊢} → M ⟶ N → ¬ (Value M)
⟶-¬value {N = N} M⟶N VM = value-¬⟶ VM (N , M⟶N)

⟶-det : ∀ {n : ℕ}{M N P : n ⊢} → M ⟶ N → M ⟶ P → N ≡ P
⟶-det n p = {!!}
-}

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

`Step* Ms` states there must be one term that can make progress in `Ms`.

```
data Step* : List (0 ⊢) → Set where
  step-head :
      Step* Ms
   →  ------------------
      Step* (M ∷ Ms)

  step-tail :
      M ⟶ N
   →  ------------------
      Step* (M ∷ Ms)
```

Progress for lists of terms: either it is empty, or there is a term that can make progress.

```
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
-- TODO: simplify later by using `Any` in the evaluation rules
constr-step : Any (_⟶ N) Ms → ∃ λ Ns → constr i Ms ⟶ constr i Ns
constr-step (here M⟶N) = _ , ξ-constr-head M⟶N
constr-step (there any) with constr-step any
... | _ , constr⟶constr = _ , ξ-constr-tail constr⟶constr

constr-fail : Any (_≡ error) Ms → constr i Ms ⟶ error
constr-fail (here refl) = E-constr-head
constr-fail (there any) with constr-fail any
... | constr⟶constr = E-constr-tail constr⟶constr

progress-constr : Progress* Ms → Progress (constr i Ms)
progress-constr (step any) with constr-step any
... | _ , constr⟶constr = step constr⟶constr
progress-constr (done all) = done (constr all)
progress-constr (fail any) = step (constr-fail any)

progress : (M : 0 ⊢) → Progress M
progress* : (Ms : List (0 ⊢)) → Progress* Ms

progress* [] = done []
progress* (M ∷ Ms) with progress M | progress* Ms
... | step M⟶N | _ = step (here M⟶N)
... | done _ | step Ms⟶Ns = step (there Ms⟶Ns)
... | done V | done Vs = done (V ∷ Vs)
... | done M | fail Ms = fail (there Ms)
... | fail | ps = fail (here refl)

progress (` ())
progress (ƛ M) = done ƛ
progress (L · R) with progress L
... | fail = step E-·₁
... | step L⟶L' = step (ξ-·₁ L⟶L')
... | done VL with progress R
...   | fail = step E-·₂
...   | step R⟶R' = step (ξ-·₂ VL R⟶R')
...   | done VR with VL
...     | delay = step E-·-delay
...     | ƛ = step (β-·-ƛ VR)
...     | con = step E-·-con
...     | constr x = step E-·-constr
progress ((force t) · R) | done VL | done VR | unsat₀ s v = step (E-·-builtin (sat-force-step {t = t} s))
progress ((force t) · R) | done VL | done VR | unsat₀₋₁ s v with sat (force t) in sat-ft
... | no-builtin = contradiction (Eq.trans (Eq.sym sat-ft) (sat-force-step {t = t} s)) λ ()
... | want zero zero = step (ξ-·₁ (β-force-builtin sat-ft))
... | want zero (suc zero)  = step (β-·-builtin (sat-app-step {t = force t} {t₁ = R} sat-ft))
... | want zero (suc (suc a₁)) = done (unsat₁ sat-ft VL VR)
... | want (suc a₀) a₁ = step (E-·-builtin sat-ft)
progress ((t · t₁) · R) | done VL | done VR | unsat₁ sat-l≡want v v₁ with sat (t · t₁) in sat-L
...       | no-builtin = contradiction (Eq.trans (Eq.sym (sat-app-step {t = t} {t₁ = t₁} sat-l≡want)) sat-L ) λ ()
...       | want (suc a₀) a₁ = step (E-·-builtin sat-L)
...       | want zero zero = step (ξ-·₁ (β-·-builtin sat-L))
...       | want zero (suc zero) = step (β-·-builtin (sat-app-step {t = t · t₁} {t₁ = R} sat-L))
...       | want zero (suc (suc a₁)) = done (unsat₁ sat-L VL VR)
progress ((builtin b) · R) | done VL | done VR | builtin with arity b in arity-b
... | a₁ with arity₀ b in arity₀-b
...   | suc a₀ = step (E-·-builtin (cong₂ want arity₀-b arity-b))
progress (builtin b · R) | done VL | done VR | builtin | suc zero | zero  = step (β-·-builtin (sat-app-step {t = (builtin b)} {t₁ = R} (cong₂ want arity₀-b arity-b)))
progress (builtin b · R) | done VL | done VR | builtin | suc (suc a₁) | zero  = done (unsat₁ (cong₂ want arity₀-b arity-b) VL VR)
progress (force m) with progress m
... | step x = step (ξ-force x)
... | fail = step E-force
... | done x with sat m in sat-m
...   | want zero a₁ = step (E-force-builtin sat-m)
...   | want (suc (suc a₀)) a₁ = done (unsat₀ sat-m x)
...   | want (suc zero) zero = step (β-force-builtin (sat-force-step {t = m} sat-m))
...   | want (suc zero) (suc a₁) = done (unsat₀₋₁ sat-m x)
progress (force (ƛ m)) | done Vm | no-builtin = step E-force-ƛ
progress (force (m · m₁)) | done (unsat₁ sat-m≡want Vm Vm₁) | no-builtin = contradiction (Eq.trans (Eq.sym sat-m) (sat-app-step {t = m} {t₁ = m₁} sat-m≡want)) λ ()
progress (force (force m)) | done (unsat₀ sat-m≡want v) | no-builtin = contradiction (Eq.trans (Eq.sym sat-m) (sat-force-step {t = m} sat-m≡want)) λ ()
progress (force (force m)) | done (unsat₀₋₁ sat-m≡want v) | no-builtin = contradiction (Eq.trans (Eq.sym sat-m) (sat-force-step {t = m} sat-m≡want)) λ ()
progress (force (delay m)) | done Vm | no-builtin = step β-force
progress (force (con x)) | done Vm | no-builtin = step E-force-con
progress (force (constr i xs)) | done Vm | no-builtin = step E-force-constr
progress (force (case m ts)) | done () | no-builtin
progress (force error) | done Vm | no-builtin = step E-force

progress (delay M) = done delay
progress (con v) = done con
progress (constr i []) = done (constr All.[])
progress (constr i Ms) = progress-constr (progress* Ms)
progress (case (ƛ x) ts) = step E-case-ƛ
progress (case (x · x₁) ts) with progress (x · x₁)
... | step x₂ = step (ξ-case x₂)
... | done (unsat₁ s Vm Vm₁) = step (E-case-unsat₁ (sat-app-step {t = x} {t₁ = x₁} s))
progress (case (force x) ts) with progress (force x)
... | step x₁ = step (ξ-case x₁)
... | done (unsat₀ s Vm) = step (E-case-unsat₀ (sat-force-step {t = x} s))
... | done (unsat₀₋₁ s Vm) = step (E-case-unsat₁ (sat-force-step {t = x} s))
progress (case (delay x) ts) = step E-case-delay
progress (case (con x) ts) = step E-case-con
progress (case (constr i xs) ts) with lookup? i ts in lookup-i
... | nothing = step (E-case lookup-i)
... | just t = step (β-case lookup-i)
progress (case (case x ts₁) ts) with progress (case x ts₁)
... | step x' = step (ξ-case x')
... | done ()
progress (case (builtin b) ts) = step E-case-builtin
progress (case error ts) = step E-case-error
progress (builtin b) = done builtin
progress error = fail
```

## Determinism

```
postulate
  determinism : M ⟶* N → M ⟶* L → N ≡ L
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
  with determinism L⟶*R L⟶*Q
... | refl = reduce M⟶*R N⟶*Q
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
_ = β-·-ƛ con

_ : ƛ (` zero) · con-integer 42 ⟶* con-integer 42
_ = β-·-ƛ con ⨾ refl

_ : ƛ (` zero) · con-integer 42 ~ᵣ con-integer 42
_ = reduce (β-·-ƛ con ⨾ refl) refl

_ :
    (ƛ (ƛ ((` (suc zero)) · (` zero))))
      · ƛ (` zero)
      · con-integer 42
  ⟶*
    con-integer 42
_ = ξ-·₁ (β-·-ƛ ƛ)
  ⨾ β-·-ƛ con
  ⨾ β-·-ƛ con
  ⨾ refl
```

Function application is strict, so an unused `error` argument results in `error`.

```
_ : (ƛ (ƛ (` (suc zero)))) · con-integer 42 · error ⟶* error
_ = ξ-·₁ (β-·-ƛ con)
  ⨾ E-·₂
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
