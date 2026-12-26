---
title: Builtins
layout: page
---

This module contains the formalisation of builtins.

```
module Builtin where
```


## TODO: add the rest of the builtins

After the metatheory is synced with the rest of the codebase, remove the following pragma:

```
{-# FOREIGN GHC {-# OPTIONS_GHC -Wno-incomplete-patterns #-} #-}
```

## Imports

```
open import Data.Bool using (Bool;true;false)
open import Data.Maybe using (Maybe;just;nothing;_>>=_)
open import Data.List using (List; _∷_; [])
open import Data.Nat using (ℕ;suc)
open import Data.Integer using (ℤ; +_)
open import Agda.Builtin.Nat using (_==_)
open import Data.Fin using (Fin) renaming (zero to Z; suc to S)
open import Data.List.NonEmpty using (List⁺;_∷⁺_;[_];reverse;length)
open import Data.Product using (Σ;proj₁;proj₂)
open import Relation.Binary using (DecidableEquality)

open import Data.Bool using (Bool)
open import Agda.Builtin.Int using (Int)
open import Agda.Builtin.String using (String)
open import Builtin.ByteString.Base using (ByteString)
open import Builtin.CByteString using (cBS;mkCByteString)
open import Utils using (Maybe;DATA;Value;Bls12-381-G1-Element;Bls12-381-G2-Element;Bls12-381-MlResult;♯;Array)
import Utils as U
open import Builtin.Signature using (Sig;sig;_⊢♯;_/_⊢⋆;Args)
                 using (integer;string;bytestring;unit;bool;pdata;value;bls12-381-g1-element;bls12-381-g2-element;bls12-381-mlresult)
open _⊢♯ renaming (pair to bpair; list to blist; array to barray)
open _/_⊢⋆
open import Builtin.Constant.AtomicType

open import Utils.Reflection using (defDec;defShow;defEnum;defListConstructors)
```

## Built-in functions

The type `Builtin` contains an enumeration of the built-in functions.

```
data Builtin : Set where
  -- Integers
  addInteger                      : Builtin
  subtractInteger                 : Builtin
  multiplyInteger                 : Builtin
  divideInteger                   : Builtin
  quotientInteger                 : Builtin
  remainderInteger                : Builtin
  modInteger                      : Builtin
  equalsInteger                   : Builtin
  lessThanInteger                 : Builtin
  lessThanEqualsInteger           : Builtin
  -- Bytestrings
  appendByteString                : Builtin
  consByteString                  : Builtin
  sliceByteString                 : Builtin
  lengthOfByteString              : Builtin
  indexByteString                 : Builtin
  equalsByteString                : Builtin
  lessThanByteString              : Builtin
  lessThanEqualsByteString        : Builtin
  -- Cryptography and hashes
  sha2-256                        : Builtin
  sha3-256                        : Builtin
  blake2b-256                     : Builtin
  verifyEd25519Signature          : Builtin
  verifyEcdsaSecp256k1Signature   : Builtin
  verifySchnorrSecp256k1Signature : Builtin
  -- String
  appendString                    : Builtin
  equalsString                    : Builtin
  encodeUtf8                      : Builtin
  decodeUtf8                      : Builtin
  -- Bool
  ifThenElse                      : Builtin
  -- Unit
  chooseUnit                      : Builtin
  -- Tracing
  trace                           : Builtin
  -- Pairs
  fstPair                         : Builtin
  sndPair                         : Builtin
  -- Lists
  chooseList                      : Builtin
  mkCons                          : Builtin
  headList                        : Builtin
  tailList                        : Builtin
  nullList                        : Builtin
  -- Arrays
  lengthOfArray                   : Builtin
  listToArray                     : Builtin
  indexArray                      : Builtin
  -- Data
  chooseData                      : Builtin
  constrData                      : Builtin
  mapData                         : Builtin
  listData                        : Builtin
  iData                           : Builtin
  bData                           : Builtin
  unConstrData                    : Builtin
  unMapData                       : Builtin
  unListData                      : Builtin
  unIData                         : Builtin
  unBData                         : Builtin
  equalsData                      : Builtin
  serialiseData                   : Builtin
  -- Value
  insertCoin                      : Builtin
  lookupCoin                      : Builtin
  unionValue                      : Builtin
  valueContains                   : Builtin
  scaleValue                      : Builtin
  valueData                       : Builtin
  unValueData                     : Builtin
  -- Misc constructors
  mkPairData                      : Builtin
  mkNilData                       : Builtin
  mkNilPairData                   : Builtin
  -- Initial BLS12-381 operations
  -- G1
  bls12-381-G1-add                : Builtin
  bls12-381-G1-neg                : Builtin
  bls12-381-G1-scalarMul          : Builtin
  bls12-381-G1-equal              : Builtin
  bls12-381-G1-hashToGroup        : Builtin
  bls12-381-G1-compress           : Builtin
  bls12-381-G1-uncompress         : Builtin
  -- G2
  bls12-381-G2-add                : Builtin
  bls12-381-G2-neg                : Builtin
  bls12-381-G2-scalarMul          : Builtin
  bls12-381-G2-equal              : Builtin
  bls12-381-G2-hashToGroup        : Builtin
  bls12-381-G2-compress           : Builtin
  bls12-381-G2-uncompress         : Builtin
  -- Pairing
  bls12-381-millerLoop            : Builtin
  bls12-381-mulMlResult           : Builtin
  bls12-381-finalVerify           : Builtin
  -- Keccak-256, Blake2b-224
  keccak-256                      : Builtin
  blake2b-224                     : Builtin
  -- Bitwise operations
  byteStringToInteger             : Builtin
  integerToByteString             : Builtin
  andByteString                   : Builtin
  orByteString                    : Builtin
  xorByteString                   : Builtin
  complementByteString            : Builtin
  readBit                         : Builtin
  writeBits                       : Builtin
  replicateByte                   : Builtin
  shiftByteString                 : Builtin
  rotateByteString                : Builtin
  countSetBits                    : Builtin
  findFirstSetBit                 : Builtin
  -- Ripemd-160
  ripemd-160                      : Builtin
  -- Modular Exponentiation
  expModInteger                   : Builtin
  -- DropList
  dropList                        : Builtin
  -- BLS12-381 multi-scalar-multiplication
  bls12-381-G1-multiScalarMul     : Builtin
  bls12-381-G2-multiScalarMul     : Builtin

  -- batch 7
  multiIndexArray                 : Builtin
  policies                        : Builtin
  assetCount                      : Builtin
  keepPolicies                    : Builtin
  dropPolicies                    : Builtin

```

## Signatures

The following module defines a `signature` function assigning to each builtin an abstract type.

```
private module SugaredSignature where
```
Syntactic sugar for writing the signature of built-ins.
This is defined in its own module so that these definitions are not exported.

Signature types can have two kinds of polymorphic variables: variables that
range over arbitrary types (of kind *) and variables that range over builtin
types (of kind ♯). In order to distinguish them in the sugares syntax we write
with an uppercase variables of kind *, and with lowercase variables of kind ♯.

The arguments of signature types (argument types) are of type `n⋆ / n♯ ⊢⋆`, for
n⋆ free variables of kind *, and n♯ free variables of kind ♯. However,
shorthands for types, such  as `integer`, `bool`, etc are of type `n♯ ⊢♯`, and
hence need to be embedded into `n⋆ / n♯ ⊢⋆` using the postfix constructor `↑`.

```
    open import Data.Product using (_×_) renaming (_,_ to _,,_)

    -- number of different type variables
    ∙ ∀a ∀b,a ∀A ∀A,a : ℕ × ℕ
    ∙    = (0 ,, 0)
    ∀a   = (0 ,, 1)
    ∀b,a = (0 ,, 2)
    ∀A   = (1 ,, 0)
    ∀A,a = (1 ,, 1)

    -- names for type variables of kind ⋆
    A :  ∀{n⋆ n♯} → suc n⋆ / n♯ ⊢⋆
    A = ` Z

    B :  ∀{n⋆ n♯} → suc (suc n⋆) / n♯ ⊢⋆
    B = ` (S Z)

    -- names for type variables of kind ♯
    a : ∀{n♯} → suc n♯ ⊢♯
    a = ` Z

    b : ∀{n♯} → suc (suc n♯) ⊢♯
    b = ` (S Z)

    pair : ∀{n⋆ n♯} → n♯ ⊢♯ → n♯ ⊢♯ → n⋆ / n♯ ⊢⋆
    pair a b = (bpair a b) ↑

    list :  ∀{n⋆ n♯} → n♯ ⊢♯ → n⋆ / n♯ ⊢⋆
    list a = (blist a) ↑

    array :  ∀{n⋆ n♯} → n♯ ⊢♯ → n⋆ / n♯ ⊢⋆
    array a = (barray a) ↑
```

### Operators for constructing signatures

The following operators are used to express signatures in a familiar way,
but ultimately, they construct a Sig

An expression
  n⋆×n♯ [ t₁ , t₂ , t₃ ]⟶ tᵣ

is actually parsed as
  (((n⋆×n♯ [ t₁) , t₂) , t₃) ]⟶ tᵣ

and constructs a signature

sig n⋆ n♯ (t₃ ∷ t₂ ∷ t₁) tᵣ

```
    ArgSet : Set
    ArgSet = Σ (ℕ × ℕ) (λ { (n⋆ ,, n♯) → Args n⋆ n♯})

    ArgTy : ArgSet → Set
    ArgTy ((n⋆ ,, n♯) ,, _) = n⋆ / n♯ ⊢⋆

    infix 12 _[_
    _[_ : (nn : ℕ × ℕ)  → proj₁ nn / proj₂ nn ⊢⋆ → ArgSet
    _[_ (n⋆ ,, n♯) x = (n⋆ ,, n♯) ,, [ x ]

    infixl 10 _,_
    _,_ : (p : ArgSet) → ArgTy p → ArgSet
    _,_ ((n⋆ ,, n♯) ,, args) arg = (n⋆ ,, n♯) ,, arg  ∷⁺ args

    infix 8 _]⟶_
    _]⟶_ : (p : ArgSet) → ArgTy p → Sig
    _]⟶_ ((n⋆ ,, n♯) ,, as) res = sig n⋆ n♯ as res
```

    The signature of each builtin

```
    signature : Builtin → Sig
    signature addInteger                      = ∙ [ integer ↑ , integer ↑ ]⟶ integer ↑
    signature subtractInteger                 = ∙ [ integer ↑ , integer ↑ ]⟶ integer ↑
    signature multiplyInteger                 = ∙ [ integer ↑ , integer ↑ ]⟶ integer ↑
    signature divideInteger                   = ∙ [ integer ↑ , integer ↑ ]⟶ integer ↑
    signature quotientInteger                 = ∙ [ integer ↑ , integer ↑ ]⟶ integer ↑
    signature remainderInteger                = ∙ [ integer ↑ , integer ↑ ]⟶ integer ↑
    signature modInteger                      = ∙ [ integer ↑ , integer ↑ ]⟶ integer ↑
    signature equalsInteger                   = ∙ [ integer ↑ , integer ↑ ]⟶ bool ↑
    signature lessThanInteger                 = ∙ [ integer ↑ , integer ↑ ]⟶ bool ↑
    signature lessThanEqualsInteger           = ∙ [ integer ↑ , integer ↑ ]⟶ bool ↑
    signature appendByteString                = ∙ [ bytestring ↑ , bytestring ↑ ]⟶ bytestring ↑
    signature consByteString                  = ∙ [ integer ↑ , bytestring ↑ ]⟶ bytestring ↑
    signature sliceByteString                 = ∙ [ integer ↑ , integer ↑ , bytestring ↑ ]⟶ bytestring ↑
    signature lengthOfByteString              = ∙ [ bytestring ↑ ]⟶ integer ↑
    signature indexByteString                 = ∙ [ bytestring ↑ , integer ↑ ]⟶ integer ↑
    signature equalsByteString                = ∙ [ bytestring ↑ , bytestring ↑ ]⟶ bool ↑
    signature lessThanByteString              = ∙ [ bytestring ↑ , bytestring ↑ ]⟶ bool ↑
    signature lessThanEqualsByteString        = ∙ [ bytestring ↑ , bytestring ↑ ]⟶ bool ↑
    signature sha2-256                        = ∙ [ bytestring ↑ ]⟶ bytestring ↑
    signature sha3-256                        = ∙ [ bytestring ↑ ]⟶ bytestring ↑
    signature blake2b-224                     = ∙ [ bytestring ↑ ]⟶ bytestring ↑
    signature blake2b-256                     = ∙ [ bytestring ↑ ]⟶ bytestring ↑
    signature keccak-256                      = ∙ [ bytestring ↑ ]⟶ bytestring ↑
    signature ripemd-160                      = ∙ [ bytestring ↑ ]⟶ bytestring ↑
    signature verifyEd25519Signature          = ∙ [ bytestring ↑ , bytestring ↑ , bytestring ↑ ]⟶ bool ↑
    signature verifyEcdsaSecp256k1Signature   = ∙ [ bytestring ↑ , bytestring ↑ , bytestring ↑ ]⟶ bool ↑
    signature verifySchnorrSecp256k1Signature = ∙ [ bytestring ↑ , bytestring ↑ , bytestring ↑ ]⟶ bool ↑
    signature appendString                    = ∙ [ string ↑ , string ↑ ]⟶ string ↑
    signature equalsString                    = ∙ [ string ↑ , string ↑ ]⟶ bool ↑
    signature encodeUtf8                      = ∙ [ string ↑ ]⟶ bytestring ↑
    signature decodeUtf8                      = ∙ [ bytestring ↑ ]⟶ string ↑
    signature ifThenElse                      = ∀A [ bool ↑ , A , A ]⟶ A
    signature chooseUnit                      = ∀A [ unit ↑ , A ]⟶ A
    signature trace                           = ∀A [ string ↑ , A ]⟶ A
    signature fstPair                         = ∀b,a [ pair b a ]⟶ b ↑
    signature sndPair                         = ∀b,a [ pair b a ]⟶ a ↑
    signature chooseList                      = ∀A,a [ list a , A , A ]⟶ A
    signature mkCons                          = ∀a [ a ↑ , list a ]⟶ list a
    signature headList                        = ∀a [ list a ]⟶ a ↑
    signature tailList                        = ∀a [ list a ]⟶ list a
    signature nullList                        = ∀a [ list a ]⟶ bool ↑
    signature lengthOfArray                   = ∀a [ array a ]⟶ integer ↑
    signature listToArray                     = ∀a [ list a ]⟶ array a
    signature indexArray                      = ∀a [ array a , integer ↑ ]⟶ a ↑
    signature chooseData                      = ∀A [ pdata ↑ , A , A , A , A , A ]⟶ A
    signature constrData                      = ∙ [ integer ↑ , list pdata ]⟶ pdata ↑
    signature mapData                         = ∙ [ list (bpair pdata pdata) ]⟶ pdata ↑
    signature listData                        = ∙ [ list pdata ]⟶ pdata ↑
    signature iData                           = ∙ [ integer ↑ ]⟶ pdata ↑
    signature bData                           = ∙ [ bytestring ↑ ]⟶ pdata ↑
    signature unConstrData                    = ∙ [ pdata ↑ ]⟶ pair integer (blist pdata)
    signature unMapData                       = ∙ [ pdata ↑ ]⟶ list (bpair pdata pdata)
    signature unListData                      = ∙ [ pdata ↑ ]⟶ list pdata
    signature unIData                         = ∙ [ pdata ↑ ]⟶ integer ↑
    signature unBData                         = ∙ [ pdata ↑ ]⟶ bytestring ↑
    signature equalsData                      = ∙ [ pdata ↑ , pdata ↑ ]⟶ bool ↑
    signature serialiseData                   = ∙ [ pdata ↑ ]⟶ bytestring ↑
    signature mkPairData                      = ∙ [ pdata ↑ , pdata ↑ ]⟶ pair pdata pdata
    signature mkNilData                       = ∙ [ unit ↑ ]⟶ list pdata
    signature mkNilPairData                   = ∙ [ unit ↑ ]⟶ list (bpair pdata pdata)
    signature insertCoin                      = ∙ [ bytestring ↑ , bytestring ↑ , integer ↑ , value ↑ ]⟶ value ↑
    signature lookupCoin                      = ∙ [ bytestring ↑ , bytestring ↑ , value ↑ ]⟶ integer ↑
    signature unionValue                      = ∙ [ value ↑ , value ↑ ]⟶ value ↑
    signature valueContains                   = ∙ [ value ↑ , value ↑ ]⟶ bool ↑
    signature scaleValue                      = ∙ [ integer ↑ , value ↑ ]⟶ value ↑
    signature valueData                       = ∙ [ value ↑ ]⟶ pdata ↑
    signature unValueData                     = ∙ [ pdata ↑ ]⟶ value ↑
    signature bls12-381-G1-add                = ∙ [ bls12-381-g1-element ↑ , bls12-381-g1-element ↑ ]⟶ bls12-381-g1-element ↑
    signature bls12-381-G1-neg                = ∙ [ bls12-381-g1-element ↑ ]⟶ bls12-381-g1-element ↑
    signature bls12-381-G1-scalarMul          = ∙ [ integer ↑ , bls12-381-g1-element ↑ ]⟶ bls12-381-g1-element ↑
    signature bls12-381-G1-equal              = ∙ [ bls12-381-g1-element ↑ , bls12-381-g1-element ↑ ]⟶ bool ↑
    signature bls12-381-G1-hashToGroup        = ∙ [ bytestring ↑ , bytestring ↑ ]⟶ bls12-381-g1-element ↑
    signature bls12-381-G1-compress           = ∙ [ bls12-381-g1-element ↑ ]⟶ bytestring ↑
    signature bls12-381-G1-uncompress         = ∙ [ bytestring ↑ ]⟶ bls12-381-g1-element ↑
    signature bls12-381-G2-add                = ∙ [ bls12-381-g2-element ↑ , bls12-381-g2-element ↑ ]⟶ bls12-381-g2-element ↑
    signature bls12-381-G2-neg                = ∙ [ bls12-381-g2-element ↑ ]⟶ bls12-381-g2-element ↑
    signature bls12-381-G2-scalarMul          = ∙ [ integer ↑ , bls12-381-g2-element ↑ ]⟶ bls12-381-g2-element ↑
    signature bls12-381-G2-equal              = ∙ [ bls12-381-g2-element ↑ , bls12-381-g2-element ↑ ]⟶ bool ↑
    signature bls12-381-G2-hashToGroup        = ∙ [ bytestring ↑ , bytestring ↑ ]⟶ bls12-381-g2-element ↑
    signature bls12-381-G2-compress           = ∙ [ bls12-381-g2-element ↑ ]⟶ bytestring ↑
    signature bls12-381-G2-uncompress         = ∙ [ bytestring ↑ ]⟶ bls12-381-g2-element ↑
    signature bls12-381-millerLoop            = ∙ [ bls12-381-g1-element ↑ , bls12-381-g2-element ↑ ]⟶ bls12-381-mlresult ↑
    signature bls12-381-mulMlResult           = ∙ [ bls12-381-mlresult ↑ , bls12-381-mlresult ↑ ]⟶ bls12-381-mlresult ↑
    signature bls12-381-finalVerify           = ∙ [ bls12-381-mlresult ↑ , bls12-381-mlresult ↑ ]⟶ bool ↑
    signature byteStringToInteger             = ∙ [ bool ↑ , bytestring ↑ ]⟶ integer ↑
    signature integerToByteString             = ∙ [ bool ↑ , integer ↑ , integer ↑ ]⟶  bytestring ↑
    signature andByteString                   = ∙ [ bool ↑ , bytestring ↑ , bytestring ↑ ]⟶  bytestring ↑
    signature orByteString                    = ∙ [ bool ↑ , bytestring ↑ , bytestring ↑ ]⟶  bytestring ↑
    signature xorByteString                   = ∙ [ bool ↑ , bytestring ↑ , bytestring ↑ ]⟶  bytestring ↑
    signature complementByteString            = ∙ [ bytestring ↑ ]⟶  bytestring ↑
    signature readBit                         = ∙ [ bytestring ↑ , integer ↑ ]⟶  bool ↑
    signature writeBits                       = ∙ [ bytestring ↑ , list integer , bool ↑ ]⟶  bytestring ↑
    signature replicateByte                   = ∙ [ integer ↑ , integer ↑ ]⟶  bytestring ↑
    signature shiftByteString                 = ∙ [ bytestring ↑ , integer ↑ ]⟶  bytestring ↑
    signature rotateByteString                = ∙ [ bytestring ↑ , integer ↑ ]⟶  bytestring ↑
    signature countSetBits                    = ∙ [ bytestring ↑ ]⟶  integer ↑
    signature findFirstSetBit                 = ∙ [ bytestring ↑ ]⟶  integer ↑
    signature expModInteger                   = ∙ [ integer ↑ , integer ↑ , integer ↑ ]⟶  integer ↑
    signature dropList                        = ∀a [ integer ↑ , list a ]⟶ list a
    signature bls12-381-G1-multiScalarMul     = ∙ [ list integer , list bls12-381-g1-element ]⟶ bls12-381-g1-element ↑
    signature bls12-381-G2-multiScalarMul     = ∙ [ list integer , list bls12-381-g2-element ]⟶ bls12-381-g2-element ↑
    signature multiIndexArray                 = ∀a [ array a , list integer ]⟶ list a
    signature policies                        = ∙ [ value ↑ ]⟶ list bytestring
    signature assetCount                      = ∙ [ value ↑ ]⟶ integer ↑
    signature keepPolicies                    = ∙ [ list bytestring , value ↑ ]⟶ value ↑
    signature dropPolicies                    = ∙ [ list bytestring , value ↑ ]⟶ value ↑

open SugaredSignature using (signature) public

-- The number of type arguments expected
arity₀ : Builtin → ℕ
arity₀ b = (Sig.fv⋆ (signature b)) Data.Nat.+ (Sig.fv♯ (signature b))

-- This should be arity₁ but is left as arity because it is used
-- elsewhere
arity : Builtin → ℕ
arity b = length (Sig.args (signature b))

```

## GHC Mappings

Each Agda built-in name must be mapped to a Haskell name.

```
{-# FOREIGN GHC import PlutusCore.Default #-}
{-# COMPILE GHC Builtin = data DefaultFun ( AddInteger
                                          | SubtractInteger
                                          | MultiplyInteger
                                          | DivideInteger
                                          | QuotientInteger
                                          | RemainderInteger
                                          | ModInteger
                                          | EqualsInteger
                                          | LessThanInteger
                                          | LessThanEqualsInteger
                                          | AppendByteString
                                          | ConsByteString
                                          | SliceByteString
                                          | LengthOfByteString
                                          | IndexByteString
                                          | EqualsByteString
                                          | LessThanByteString
                                          | LessThanEqualsByteString
                                          | Sha2_256
                                          | Sha3_256
                                          | Blake2b_256
                                          | VerifyEd25519Signature
                                          | VerifyEcdsaSecp256k1Signature
                                          | VerifySchnorrSecp256k1Signature
                                          | AppendString
                                          | EqualsString
                                          | EncodeUtf8
                                          | DecodeUtf8
                                          | IfThenElse
                                          | ChooseUnit
                                          | Trace
                                          | FstPair
                                          | SndPair
                                          | ChooseList
                                          | MkCons
                                          | HeadList
                                          | TailList
                                          | NullList
                                          | LengthOfArray
                                          | ListToArray
                                          | IndexArray
                                          | ChooseData
                                          | ConstrData
                                          | MapData
                                          | ListData
                                          | IData
                                          | BData
                                          | UnConstrData
                                          | UnMapData
                                          | UnListData
                                          | UnIData
                                          | UnBData
                                          | EqualsData
                                          | SerialiseData
                                          | InsertCoin
                                          | LookupCoin
                                          | UnionValue
                                          | ValueContains
                                          | ScaleValue
                                          | ValueData
                                          | UnValueData
                                          | MkPairData
                                          | MkNilData
                                          | MkNilPairData
                                          | Bls12_381_G1_add
                                          | Bls12_381_G1_neg
                                          | Bls12_381_G1_scalarMul
                                          | Bls12_381_G1_equal
                                          | Bls12_381_G1_hashToGroup
                                          | Bls12_381_G1_compress
                                          | Bls12_381_G1_uncompress
                                          | Bls12_381_G2_add
                                          | Bls12_381_G2_neg
                                          | Bls12_381_G2_scalarMul
                                          | Bls12_381_G2_equal
                                          | Bls12_381_G2_hashToGroup
                                          | Bls12_381_G2_compress
                                          | Bls12_381_G2_uncompress
                                          | Bls12_381_millerLoop
                                          | Bls12_381_mulMlResult
                                          | Bls12_381_finalVerify
                                          | Keccak_256
                                          | Blake2b_224
                                          | ByteStringToInteger
                                          | IntegerToByteString
                                          | AndByteString
                                          | OrByteString
                                          | XorByteString
                                          | ComplementByteString
                                          | ReadBit
                                          | WriteBits
                                          | ReplicateByte
                                          | ShiftByteString
                                          | RotateByteString
                                          | CountSetBits
                                          | FindFirstSetBit
                                          | Ripemd_160
                                          | ExpModInteger
                                          | DropList
                                          | Bls12_381_G1_multiScalarMul
                                          | Bls12_381_G2_multiScalarMul
                                          | MultiIndexArray
                                          | Policies
                                          | AssetCount
                                          | KeepPolicies
                                          | DropPolicies
                                          ) #-}
```

### Abstract semantics of builtins

We need to postulate the Agda type of built-in functions
whose semantics are provided by a Haskell function.

The semantics of the ByteString builtins is defined in `Builtin.ByteString`.

Note that the conformance unit tests under `Conformance` (see
`Conformance.Eval`) are only proved for builtins whose semantics are fully
defined in Agda. If you replace one of these postulates with a definition,
mark it as supported in `builtinSupported` in `plutus-conformance/agda-gen/Main.hs`
and regenerate the tests with `generate-agda-typecheck-conformance`.

```
postulate
  HSSHA2-256                  : ByteString → ByteString
  HSSHA3-256                  : ByteString → ByteString
  HSBLAKE2B-256               : ByteString → ByteString
  HSverifyEd25519Sig          : ByteString → ByteString → ByteString → Maybe Bool
  verifyEcdsaSecp256k1Sig     : ByteString → ByteString → ByteString → Maybe Bool
  HSverifySchnorrSecp256k1Sig : ByteString → ByteString → ByteString → Maybe Bool
  ENCODEUTF8                  : String → ByteString
  HSDECODEUTF8                : ByteString → Maybe String
  serialiseDATA               : DATA → ByteString
  insertCOIN                  : ByteString → ByteString → Int → Value → Maybe Value
  lookupCOIN                  : ByteString → ByteString → Value → Int
  unionVALUE                  : Value → Value → Maybe Value
  valueCONTAINS               : Value → Value → Maybe Bool
  scaleVALUE                  : Int → Value → Maybe Value
  valueDATA                   : Value → Maybe DATA
  unValueDATA                 : DATA → Maybe Value
  BLS12-381-G1-add            : Bls12-381-G1-Element → Bls12-381-G1-Element → Bls12-381-G1-Element
  BLS12-381-G1-neg            : Bls12-381-G1-Element → Bls12-381-G1-Element
  BLS12-381-G1-scalarMul      : Int → Bls12-381-G1-Element → Bls12-381-G1-Element
  BLS12-381-G1-equal          : Bls12-381-G1-Element → Bls12-381-G1-Element → Bool
  HSBLS12-381-G1-hashToGroup  : ByteString → ByteString → Maybe Bls12-381-G1-Element
  BLS12-381-G1-compress       : Bls12-381-G1-Element → ByteString
  BLS12-381-G1-uncompress     : ByteString → Maybe Bls12-381-G1-Element -- FIXME: this really returns Either BLSTError Element
  BLS12-381-G2-add            : Bls12-381-G2-Element → Bls12-381-G2-Element → Bls12-381-G2-Element
  BLS12-381-G2-neg            : Bls12-381-G2-Element → Bls12-381-G2-Element
  BLS12-381-G2-scalarMul      : Int → Bls12-381-G2-Element → Bls12-381-G2-Element
  BLS12-381-G2-equal          : Bls12-381-G2-Element → Bls12-381-G2-Element → Bool
  HSBLS12-381-G2-hashToGroup  : ByteString → ByteString → Maybe Bls12-381-G2-Element
  BLS12-381-G2-compress       : Bls12-381-G2-Element → ByteString
  BLS12-381-G2-uncompress     : ByteString → Maybe Bls12-381-G2-Element -- FIXME: this really returns Either BLSTError Element
  BLS12-381-millerLoop        : Bls12-381-G1-Element → Bls12-381-G2-Element → Bls12-381-MlResult
  BLS12-381-mulMlResult       : Bls12-381-MlResult → Bls12-381-MlResult → Bls12-381-MlResult
  BLS12-381-finalVerify       : Bls12-381-MlResult → Bls12-381-MlResult → Bool
  HSKECCAK-256                : ByteString → ByteString
  HSBLAKE2B-224               : ByteString → ByteString
  HSRIPEMD-160                : ByteString → ByteString
  expModINTEGER               : Int -> Int -> Int -> Maybe Int
  BLS12-381-G1-multiScalarMul : List Int → List Bls12-381-G1-Element → Maybe Bls12-381-G1-Element
  BLS12-381-G2-multiScalarMul : List Int → List Bls12-381-G2-Element → Maybe Bls12-381-G2-Element
  POLICIES                    : Value → List ByteString
  assetCOUNT                  : Value → Int
  keepPOLICIES                : List ByteString → Value → Maybe Value
  dropPOLICIES                : List ByteString → Value → Maybe Value
  HSlengthOfArray             : {A : Set} → Array A → ℤ
  HSlistToArray               : {A : Set} → (ls : List A) → Array A
  HSindexArray                : {A : Set} → Array A → ℤ → A
  HSmultiIndexArray           : {A : Set} → Array A → List ℤ → Maybe (List A)
```

Some of these builtins fail if one of their ByteString arguments is longer than 65536
bytes, in addition to the failure conditions of the Haskell function. The postulates for
those have a name starting with `HS`, and do not check the bound. The builtins themselves
are defined below, and do check it.

```
SHA2-256 : ByteString → Maybe ByteString
SHA2-256 b = do
  cBS bs _ ← mkCByteString b
  just (HSSHA2-256 bs)

SHA3-256 : ByteString → Maybe ByteString
SHA3-256 b = do
  cBS bs _ ← mkCByteString b
  just (HSSHA3-256 bs)

BLAKE2B-256 : ByteString → Maybe ByteString
BLAKE2B-256 b = do
  cBS bs _ ← mkCByteString b
  just (HSBLAKE2B-256 bs)

KECCAK-256 : ByteString → Maybe ByteString
KECCAK-256 b = do
  cBS bs _ ← mkCByteString b
  just (HSKECCAK-256 bs)

BLAKE2B-224 : ByteString → Maybe ByteString
BLAKE2B-224 b = do
  cBS bs _ ← mkCByteString b
  just (HSBLAKE2B-224 bs)

RIPEMD-160 : ByteString → Maybe ByteString
RIPEMD-160 b = do
  cBS bs _ ← mkCByteString b
  just (HSRIPEMD-160 bs)

DECODEUTF8 : ByteString → Maybe String
DECODEUTF8 b = do
  cBS bs _ ← mkCByteString b
  HSDECODEUTF8 bs
```

For the signature verification builtins, only the message is bounded:

```
verifyEd25519Sig : ByteString → ByteString → ByteString → Maybe Bool
verifyEd25519Sig key message signature′ = do
  cBS msg _ ← mkCByteString message
  HSverifyEd25519Sig key msg signature′

verifySchnorrSecp256k1Sig : ByteString → ByteString → ByteString → Maybe Bool
verifySchnorrSecp256k1Sig key message signature′ = do
  cBS msg _ ← mkCByteString message
  HSverifySchnorrSecp256k1Sig key msg signature′
```

For hashing to a group, only the message is bounded, and not the domain separation tag:

```
BLS12-381-G1-hashToGroup : ByteString → ByteString → Maybe Bls12-381-G1-Element
BLS12-381-G1-hashToGroup message dst = do
  cBS msg _ ← mkCByteString message
  HSBLS12-381-G1-hashToGroup msg dst

BLS12-381-G2-hashToGroup : ByteString → ByteString → Maybe Bls12-381-G2-Element
BLS12-381-G2-hashToGroup message dst = do
  cBS msg _ ← mkCByteString message
  HSBLS12-381-G2-hashToGroup msg dst
```

### What builtin operations should be compiled to if we compile to Haskell

```
{- Note [Fixed-width integral types in builtins in Agda].  Many of the
   denotations in PlutusCore.Default.Builtins involve arguments which are of
   fixed-width integral types such as Int or Word8. These all appear as
   `integer` in Plutus Core, and the builtin machinery handles the conversion
   from Haskell's `Integer` (the underlying type of `integer`) to the
   appropriate type automatically.  If a argument of this kind doesn't fit into
   the bounds of the relevant type then *an error will occur* at run-time; this
   happens for example with `consByteString`, where the first argument must be
   in the range [0..255].  To preserve the semantics here, a bounds check must
   be performed on `Int` arguments to builtins which expect an argument of some
   fixed-width argument; this can be done using `toIntegralSized`, for example.
-}

{-# FOREIGN GHC {-# LANGUAGE TypeApplications #-} #-}
{-# FOREIGN GHC import FFI.ByteString (toHS, fromHS) #-}
{-# FOREIGN GHC import FFI.Constant (dataToHS, dataFromHS) #-}
{-# FOREIGN GHC import Debug.Trace (trace) #-}
{-# FOREIGN GHC import PlutusCore.Crypto.Hash as Hash #-}
{-# FOREIGN GHC import Data.Text.Encoding #-}
{-# FOREIGN GHC import qualified Data.Text as Text #-}
{-# FOREIGN GHC import Data.Either.Extra (eitherToMaybe) #-}

-- no binding needed for addition
-- no binding needed for subtract
-- no binding needed for multiply
-- no binding needed for divide
-- no binding needed for quotient
-- no binding needed for remainder
-- no binding needed for mod
-- no binding needed for lessthan
-- no binding needed for lessthaneq
-- no binding needed for equals

{-# COMPILE GHC HSSHA2-256 = fromHS . Hash.sha2_256 . toHS #-}
{-# COMPILE GHC HSSHA3-256 = fromHS . Hash.sha3_256 . toHS #-}
{-# COMPILE GHC HSBLAKE2B-256 = fromHS . Hash.blake2b_256 . toHS #-}
{-# FOREIGN GHC import PlutusCore.Crypto.Ed25519 #-}
{-# FOREIGN GHC import PlutusCore.Crypto.Secp256k1 #-}

-- Some builtins return results wrapped in BuiltinResult, which may perform a side-effect such as
-- writing some text to a log.  The code below provides an adaptor function which turns a
-- BuiltinResult r into Just r, where r is the real return type of the builtin.
-- TODO: deal directly with emitters in Agda?

{-# FOREIGN GHC import PlutusPrelude (reoption) #-}
{-# FOREIGN GHC import PlutusCore.Builtin (BuiltinResult) #-}
{-# FOREIGN GHC builtinResultToMaybe :: BuiltinResult a -> Maybe a #-}
{-# FOREIGN GHC builtinResultToMaybe = reoption #-}

{-# COMPILE GHC HSverifyEd25519Sig = \k m s -> builtinResultToMaybe $ verifyEd25519Signature (toHS k) (toHS m) (toHS s) #-}
{-# COMPILE GHC verifyEcdsaSecp256k1Sig = \k m s -> builtinResultToMaybe $ verifyEcdsaSecp256k1Signature (toHS k) (toHS m) (toHS s) #-}
{-# COMPILE GHC HSverifySchnorrSecp256k1Sig = \k m s -> builtinResultToMaybe $ verifySchnorrSecp256k1Signature (toHS k) (toHS m) (toHS s) #-}

{-# COMPILE GHC ENCODEUTF8 = fromHS . encodeUtf8 #-}
{-# COMPILE GHC HSDECODEUTF8 = eitherToMaybe . decodeUtf8' . toHS #-}

{-# FOREIGN GHC import Codec.Serialise (serialise) #-}
{-# FOREIGN GHC import qualified Data.ByteString.Lazy as BSL #-}
{-# COMPILE GHC serialiseDATA = fromHS . BSL.toStrict . serialise . dataToHS #-}

{-# FOREIGN GHC import PlutusCore.Value as Value #-}

{-# COMPILE GHC insertCOIN = \ccy tok x v -> builtinResultToMaybe $ Value.insertCoin (toHS ccy) (toHS tok) x v #-}
{-# COMPILE GHC lookupCOIN = \ccy tok v -> Value.lookupCoin (toHS ccy) (toHS tok) v #-}
{-# COMPILE GHC unionVALUE = \v1 v2 -> builtinResultToMaybe $ Value.unionValue v1 v2 #-}
{-# COMPILE GHC valueCONTAINS = \v1 v2 -> builtinResultToMaybe $ Value.valueContains v1 v2 #-}
{-# COMPILE GHC scaleVALUE = \n v -> builtinResultToMaybe $ Value.scaleValue n v #-}
{-# COMPILE GHC valueDATA = \v -> fmap dataFromHS $ builtinResultToMaybe $ Value.valueData v #-}
{-# COMPILE GHC unValueDATA = \d -> builtinResultToMaybe $ Value.unValueData (dataToHS d) #-}

{-# FOREIGN GHC import PlutusCore.Crypto.BLS12_381.G1 qualified as G1 #-}
{-# COMPILE GHC BLS12-381-G1-add = G1.add #-}
{-# COMPILE GHC BLS12-381-G1-neg = G1.neg #-}
{-# COMPILE GHC BLS12-381-G1-scalarMul = G1.scalarMul #-}
{-# COMPILE GHC BLS12-381-G1-equal = (==) #-}
{-# COMPILE GHC HSBLS12-381-G1-hashToGroup = \m d -> eitherToMaybe $ G1.hashToGroup (toHS m) (toHS d) #-}
{-# COMPILE GHC BLS12-381-G1-compress = fromHS . G1.compress #-}
{-# COMPILE GHC BLS12-381-G1-uncompress = eitherToMaybe . G1.uncompress . toHS #-}
{-# FOREIGN GHC import PlutusCore.Crypto.BLS12_381.G2 qualified as G2 #-}
{-# COMPILE GHC BLS12-381-G2-add = G2.add #-}
{-# COMPILE GHC BLS12-381-G2-neg = G2.neg #-}
{-# COMPILE GHC BLS12-381-G2-scalarMul = G2.scalarMul #-}
{-# COMPILE GHC BLS12-381-G2-equal = (==) #-}
{-# COMPILE GHC HSBLS12-381-G2-hashToGroup = \m d -> eitherToMaybe $ G2.hashToGroup (toHS m) (toHS d) #-}
{-# COMPILE GHC BLS12-381-G2-compress = fromHS . G2.compress #-}
{-# COMPILE GHC BLS12-381-G2-uncompress = eitherToMaybe . G2.uncompress . toHS #-}
{-# FOREIGN GHC import PlutusCore.Crypto.BLS12_381.Pairing qualified as Pairing #-}
{-# COMPILE GHC BLS12-381-millerLoop = Pairing.millerLoop #-}
{-# COMPILE GHC BLS12-381-mulMlResult = Pairing.mulMlResult #-}
{-# COMPILE GHC BLS12-381-finalVerify = Pairing.finalVerify #-}

{-# COMPILE GHC HSKECCAK-256 = fromHS . Hash.keccak_256 . toHS #-}
{-# COMPILE GHC HSBLAKE2B-224 = fromHS . Hash.blake2b_224 . toHS #-}

{-# COMPILE GHC HSRIPEMD-160 = fromHS . Hash.ripemd_160 . toHS #-}
{-# FOREIGN GHC import PlutusCore.Crypto.ExpMod qualified as ExpMod #-}
-- here we explicitly do a Natural-check on m; the builtin machinery in plutus does such a check usually implicitly
-- but we cannot use the builtin machinery here.
{-# COMPILE GHC expModINTEGER = \b e m ->
    if m < 0
    then Nothing
    else fmap fromIntegral $ builtinResultToMaybe $ ExpMod.expMod b e (fromIntegral m) #-}

{-# COMPILE GHC BLS12-381-G1-multiScalarMul = \s p -> builtinResultToMaybe $ G1.multiScalarMul s p #-}
{-# COMPILE GHC BLS12-381-G2-multiScalarMul = \s p -> builtinResultToMaybe $ G2.multiScalarMul s p #-}

{-# FOREIGN GHC import PlutusCore.Evaluation.Machine.ExMemoryUsage (ValueOuterSize(..)) #-}
{-# COMPILE GHC POLICIES = map fromHS . Value.policies #-}
{-# COMPILE GHC assetCOUNT = toInteger . Value.totalSize #-}
{-# COMPILE GHC keepPOLICIES = \ bs v -> builtinResultToMaybe (Value.keepPolicies (map toHS bs) v) #-}
{-# COMPILE GHC dropPOLICIES = \ bs v -> builtinResultToMaybe (Value.dropPolicies (map toHS bs) v) #-}


{-# FOREIGN GHC import qualified Data.Vector.Strict as Strict #-}
{-# FOREIGN GHC import qualified PlutusCore.Arrays as Arrays #-}


-- These have to consume the hidden {A : Set} param in the Agda.
{-# COMPILE GHC HSlengthOfArray = \() -> \as -> toInteger (Strict.length as) #-}
{-# COMPILE GHC HSlistToArray = \() -> Strict.fromList #-}
{-# COMPILE GHC HSindexArray = \() -> \as -> \i -> as Strict.! (fromInteger i) #-}
{-# COMPILE GHC HSmultiIndexArray = \() -> \as -> \is -> builtinResultToMaybe $ Arrays.multiIndexArray as is #-}

-- no binding needed for appendStr
-- no binding needed for traceStr
-- See Utils.List for the implementation of dropList
```

Equality of Builtins is decidable. In order to prove equality we would have to pattern match on n² cases, where n is the number of builtins. To avoid this, we identify each builtin with a natural number and defer to deciding equality on ℕ.

```

enumBuiltin : Builtin → ℕ
unquoteDef enumBuiltin = defEnum (quote Builtin) enumBuiltin

open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.TrustMe using (primTrustMe)
open import Relation.Binary.PropositionalEquality using (cong)
open import Relation.Nullary using (Dec; yes; no; ¬_)

-- TODO: this should be safe since enumBuiltin is generated; can it be proven without having to
-- explicitly match on all n² cases?
enumBuiltin-injective : (b1 b2 : Builtin) → enumBuiltin b1 ≡ enumBuiltin b2 → b1 ≡ b2
enumBuiltin-injective b1 b2 b1≡b2 = primTrustMe

decBuiltin : DecidableEquality Builtin
decBuiltin b1 b2 with (enumBuiltin b1) Data.Nat.≟ (enumBuiltin b2)
... | yes p = yes (enumBuiltin-injective b1 b2 p)
... | no np = no λ x → np (cong enumBuiltin x) 

```

We define a show function for Builtins

```
showBuiltin : Builtin → String
unquoteDef showBuiltin = defShow (quote Builtin) showBuiltin
```

`builtinList` is a list with all builtins.

```
builtinList : List Builtin
unquoteDef builtinList = defListConstructors (quote Builtin) builtinList
```
