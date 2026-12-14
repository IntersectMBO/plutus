---
title: Untyped.Semantics.Value
layout: page
---

```
module Untyped.Semantics.Value where

```

This module describes which untyped Plutus Core terms are *values*, meaning terms that
are fully evaluated.

## Imports

```
open import Untyped
open import Data.Nat using (ℕ; zero; suc)
open import Data.List using (List)
open import Data.List.Relation.Unary.All using (All)
open import Builtin
open import Builtin.Signature using (args♯; fv)

```

## Preliminaries

```
private variable
  n nf na : ℕ
  M N L : n ⊢

```

## Values

`Value` and `BApp` are mutually defined: a builtin application takes values as
arguments, and some builtin applications are themselves values. `BApp` describes builtin
applications, saturated or not; `Value` picks out the unsaturated ones.

```
data BApp : n ⊢ → (forces : ℕ) → (args : ℕ) → Set

```

Constants are already results; `delay`s and `ƛ`s are values because their bodies aren't
evaluated yet. A `constr` is a value when all its fields are. A builtin is only evaluated
once it has all of its forces and arguments, so a builtin application is a value while it
still expects an argument (`suc na`). Since forces come before arguments (see below) and
every builtin takes at least one argument, this excludes exactly the saturated
applications.

```
data Value : n ⊢ → Set where
  con : (t : TmCon) → Value {n} (con t)
  delay : (t : n ⊢) → Value (delay t)
  ƛ : (t : suc n ⊢) → Value (ƛ t)
  constr : (i : ℕ) (ts : List (n ⊢)) → All Value ts → Value (constr i ts)
  bApp : BApp M nf (suc na) → Value M

```

## Builtin applications

`BApp M nf na` says that `M` is a builtin applied to some forces and arguments,
and that it still expects `nf` more forces and `na` more term arguments.

**Convention: all forces come before any argument.** A builtin must receive every one of
its forces before its first term argument, so `force` requires non-zero `na` and `_·_`
requires `nf` to be `zero`.

```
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

β : BApp M nf na → Builtin
β (builtin b) = b
β (force M)   = β M
β (M · _)     = β M

```
