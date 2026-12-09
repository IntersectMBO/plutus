-- editorconfig-checker-disable-file
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TemplateHaskell #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}

module UntypedPlutusCore.Core.Instance.Flat where

import PlutusCore.DeBruijn (DeBruijn, NamedDeBruijn)
import PlutusCore.Name.Unique (Name)
import PlutusCore.Pretty
import PlutusCore.Version qualified as PLC
import PlutusPrelude
import UntypedPlutusCore.Core.Instance.Pretty ()
import UntypedPlutusCore.Core.Type

import Control.Lens
import Control.Monad
import Data.Proxy
import GHC.IsList (fromList)
import PlutusCore.Flat
import PlutusCore.Flat.Decoder
import PlutusCore.Flat.Encoder
import PlutusCore.Flat.Encoder.Strict (sizeListWith)
import PlutusCore.FlatInstances
import Universe

{-
The definitions in this file rely on some Flat instances defined for typed plutus core.
You can find those in PlutusCore.Flat.
-}

{- Note [Stable encoding of UPLC]
READ THIS BEFORE TOUCHING ANYTHING IN THIS FILE

We need the encoding of PLC on the blockchain to be *extremely* stable. It *must not* change
arbitrarily, otherwise we'll be unable to read back old transactions and validate them.

Consequently we don't use the derivable instances of `Flat` for the PLC types that go
on the chain.

However, the instances in this file *are* constrained by instances for names, type names,
and annotations. What's to stop the instances for *those* changing, thus changing
the overall encoding on the chain?

The answer is that what goes on the chain is *always* a `Program TyName Name ()`. The instances
for `TyName` and `Name` are nailed down here, and the instance for `()` is standard.

However, having this flexibility allows us to encode e.g. PLC with substantial annotations
(like position information) in situation where the stability is *not* critical, such as
for testing.
-}

{- Note [Encoding/decoding UPLC constructor tags using Flat]
Flat saves space when compared to CBOR by allowing tags to use the minimum
number of bits required for their encoding.

This requires specialised encode/decode functions for each constructor
that encodes a different number of possibilities. Here is a list of the
tags and their used/available encoding possibilities.

\** The BELOW table is for UPLC. **

\| Data type        | Function          | Bit Width | Total | Used | Remaining |
\|------------------|-------------------|-----------|-------|------|-----------|
\| default builtins | encodeBuiltin     | 7         | 128   | 54   | 74        |
\| Terms            | encodeTerm        | 4         | 16    | 10   | 6         |

For format stability we are manually assigning the tag values to the
constructors (and we do not use a generic algorithm that may change this order).

All encodings use the function `safeEncodeBits :: NumBits -> Word8 -> Encoding`, which encodes
at most 8 bits of data, and the first argument specifies how many bits from the 8
available are actually used. This function also checks the size of the `Word8`
argument at runtime.

Flat uses an extra function in its class definition called `size`. Since we want
to reserve some space for future data constructors and we don't want to have the
sizes desynchronised from the encoding and decoding functions we have manual
implementations for them (if they have any constructors reserved for future use).

By default, Flat does not use any space to serialise `()`.
-}

{- Note [Deserialization size limits]
In order to prevent people encoding copyright or otherwise illegal data on the chain, we would like to
restrict the amount of data that can be controlled in an unrestricted fashion by the user. Fortunately,
most of the encoding does no allow much leeway for a user to control its content (when accounting for the
structure of the format itself). The main thing to worry about is bytestrings, but even there, the flat
encoding of bytestrings is a sequence of 255-byte chunks. This is okay, since user-controlled data will
be broken up by the chunk metadata.
-}

-- | Using 4 bits to encode term tags.
termTagWidth :: NumBits
termTagWidth = 4

encodeTermTag :: Word8 -> Encoding
encodeTermTag = safeEncodeBits termTagWidth

decodeTermTag :: Get Word8
decodeTermTag = dBEBits8 termTagWidth
{-# INLINE decodeTermTag #-}

encodeTerm
  :: forall name uni fun ann
   . ( Closed uni
     , uni `Everywhere` Flat
     , Flat fun
     , Flat ann
     , Flat name
     , Flat (Binder name)
     )
  => Term name uni fun ann
  -> Encoding
encodeTerm = \case
  Var ann n -> encodeTermTag 0 <> encode ann <> encode n
  Delay ann t -> encodeTermTag 1 <> encode ann <> encodeTerm t
  LamAbs ann n t -> encodeTermTag 2 <> encode ann <> encode (Binder n) <> encodeTerm t
  Apply ann t t' -> encodeTermTag 3 <> encode ann <> encodeTerm t <> encodeTerm t'
  Constant ann c -> encodeTermTag 4 <> encode ann <> encode c
  Force ann t -> encodeTermTag 5 <> encode ann <> encodeTerm t
  Error ann -> encodeTermTag 6 <> encode ann
  Builtin ann bn -> encodeTermTag 7 <> encode ann <> encode bn
  Constr ann i es -> encodeTermTag 8 <> encode ann <> encode i <> encodeListWith encodeTerm es
  Case ann arg cs ->
    encodeTermTag 9 <> encode ann <> encodeTerm arg <> encodeListWith encodeTerm (toList cs)

-- | A term decoder parameterized by the constant decoder, version and validation predicates.
type TermDecoder name uni fun ann =
  (forall a. uni (Esc a) -> Get a)
  -> Version
  -> (SomeTypeIn uni -> Maybe String)
  -> (fun -> Maybe String)
  -> (Int -> Maybe String)
  -> Get (Term name uni fun ann)

{- Note [Passing specialized functions in class dictionaries]
A class lets polymorphic callers use a function optimized for the on-chain types.
We mark the generic function (the worker) INLINE and use it as the on-chain instance's method.
For example, the ledger gets its term decoder from this instance in @PlutusCore.Default.Flat@.

    instance DecodeTerm FakeNamedDeBruijn DefaultUni DefaultFun () where
      decodeTerm = decodeTermWorker

Consider the branch of @decodeTermWorker@ that handles an @Error@ term.

    handleTerm 6 = Error <$> decode

The call to @decode@ reads the annotation. What it reads depends on the annotation type.
When GHC inlines the worker into this instance, it knows the type is @()@. The Flat decoder
for @()@ returns @()@ without reading any input. So once the decoder has read tag 6, it can
return @Error ()@ immediately.

The caller, @decodeProgram@, can stay polymorphic. It has a @DecodeTerm name uni fun ann@
constraint and calls @decodeTerm@. When the ledger calls @decodeProgram@, it passes the
dictionary for the instance above. That dictionary already contains the optimized decoder.

When we specialize a function for on-chain use, that version goes in @PlutusCore/Default@.
The class and worker stay together in the module that defines the operation.

Other instances can share the generic worker through a top-level NOINLINE wrapper.
With NOINLINE on the default method alone, GHC could still copy the worker into each instance.
-}

decodeTermWorker
  :: forall name uni fun ann
   . (Closed uni, Flat fun, Flat ann, Flat name, Flat (Binder name))
  => TermDecoder name uni fun ann
decodeTermWorker decodeValue version constantPred builtinPred constrPred = go
  where
    go = handleTerm =<< decodeTermTag
    handleTerm 0 = Var <$> decode <*> decode
    handleTerm 1 = Delay <$> decode <*> go
    handleTerm 2 = LamAbs <$> decode <*> (unBinder <$> decode) <*> go
    handleTerm 3 = Apply <$> decode <*> go <*> go
    handleTerm 4 = do
      ann <- decode :: Get ann
      SomeTypeIn (Kinded uni) <- decodeKindedUniFlat @uni
      case checkStar uni of
        Nothing -> fail "A non-star type can't have a value to decode"
        Just Refl ->
          case constantPred (SomeTypeIn uni) of
            Nothing -> Constant ann . Some . ValueOf uni <$> decodeValue uni
            Just e -> fail e
    handleTerm 5 = Force <$> decode <*> go
    handleTerm 6 = Error <$> decode
    handleTerm 7 = do
      ann <- decode
      fun <- decode
      let t :: Term name uni fun ann
          t = Builtin ann fun
      case builtinPred fun of
        Nothing -> pure t
        Just e -> fail e
    handleTerm 8 = do
      unless (version >= PLC.plcVersion110) $
        fail $
          "'constr' is not allowed before version 1.1.0, this program has version: "
            ++ (show $ pretty version)
      Constr
        <$> decode
        <*> decode
        <*> ( do
                fields <- decodeListWith go
                case constrPred (length fields) of
                  Nothing -> pure fields
                  Just e -> fail e
            )
    handleTerm 9 = do
      unless (version >= PLC.plcVersion110) $
        fail $
          "'case' is not allowed before version 1.1.0, this program has version: " ++ (show $ pretty version)
      Case <$> decode <*> go <*> (fromList <$> decodeListWith go)
    handleTerm t = fail $ "Unknown term constructor tag: " ++ show t
{-# INLINE decodeTermWorker #-}

decodeTermWrapper
  :: (Closed uni, Flat fun, Flat ann, Flat name, Flat (Binder name))
  => TermDecoder name uni fun ann
decodeTermWrapper = decodeTermWorker
{-# NOINLINE decodeTermWrapper #-}

-- See Note [Passing specialized functions in class dictionaries].
class
  (Closed uni, Flat fun, Flat ann, Flat name, Flat (Binder name)) =>
  DecodeTerm name uni fun ann
  where
  decodeTerm :: TermDecoder name uni fun ann
  decodeTerm = decodeTermWrapper

-- We use @name@ to tell the instances apart. The ledger uses @FakeNamedDeBruijn@, so these
-- off-chain instances can leave @uni@, @fun@ and @ann@ polymorphic.
instance (Closed uni, Flat fun, Flat ann) => DecodeTerm Name uni fun ann
instance (Closed uni, Flat fun, Flat ann) => DecodeTerm DeBruijn uni fun ann
instance (Closed uni, Flat fun, Flat ann) => DecodeTerm NamedDeBruijn uni fun ann

sizeTerm
  :: forall name uni fun ann
   . ( Closed uni
     , uni `Everywhere` Flat
     , Flat fun
     , Flat ann
     , Flat name
     , Flat (Binder name)
     )
  => Term name uni fun ann
  -> NumBits
  -> NumBits
sizeTerm tm sz =
  let
    sz' = termTagWidth + sz
   in
    case tm of
      Var ann n -> size ann $ size n sz'
      Delay ann t -> size ann $ sizeTerm t sz'
      LamAbs ann n t -> size ann $ size n $ sizeTerm t sz'
      Apply ann t t' -> size ann $ sizeTerm t $ sizeTerm t' sz'
      Constant ann c -> size ann $ size c sz'
      Force ann t -> size ann $ sizeTerm t sz'
      Error ann -> size ann sz'
      Builtin ann bn -> size ann $ size bn sz'
      Constr ann i es -> size ann $ size i $ sizeListWith sizeTerm es sz'
      Case ann arg cs -> size ann $ sizeTerm arg $ sizeListWith sizeTerm (toList cs) sz'

{-| An encoder for programs.

It is not easy to use this correctly with @flat@. The simplest thing
is to go via the instance for 'UnrestrictedProgram', which uses this -}
encodeProgram
  :: forall name uni fun ann
   . ( Closed uni
     , uni `Everywhere` Flat
     , Flat fun
     , Flat ann
     , Flat name
     , Flat (Binder name)
     )
  => Program name uni fun ann
  -> Encoding
encodeProgram (Program ann v t) = encode ann <> encode v <> encodeTerm t

decodeProgram
  :: forall name uni fun ann
   . DecodeTerm name uni fun ann
  => (forall a. uni (Esc a) -> Get a)
  -> (SomeTypeIn uni -> Maybe String)
  -> (fun -> Maybe String)
  -> (Int -> Maybe String)
  -> Get (Program name uni fun ann)
decodeProgram decodeValue constantPred builtinPred constrPred = do
  ann <- decode
  v <- decode
  Program ann v <$> decodeTerm decodeValue v constantPred builtinPred constrPred
{-# INLINE decodeProgram #-}

sizeProgram
  :: forall name uni fun ann
   . ( Closed uni
     , uni `Everywhere` Flat
     , Flat fun
     , Flat ann
     , Flat name
     , Flat (Binder name)
     )
  => Program name uni fun ann
  -> NumBits
  -> NumBits
sizeProgram (Program ann v t) sz = size ann $ size v $ sizeTerm t sz

{-| A program that can be serialized without any restrictions, e.g.
on the set of allowable builtins or term constructs. It is generally
safe to use this newtype for serializing, but it should only be used
for deserializing in tests. -}
newtype UnrestrictedProgram name uni fun ann = UnrestrictedProgram {unUnrestrictedProgram :: Program name uni fun ann}
  deriving newtype (Functor)

makeWrapped ''UnrestrictedProgram

deriving newtype instance
  (Show name, GShow uni, Everywhere uni Show, Show fun, Show ann, Closed uni)
  => Show (UnrestrictedProgram name uni fun ann)

deriving via
  PrettyAny (UnrestrictedProgram name uni fun ann)
  instance
    DefaultPrettyPlcStrategy (UnrestrictedProgram name uni fun ann)
    => PrettyBy PrettyConfigPlc (UnrestrictedProgram name uni fun ann)

deriving newtype instance
  (PrettyClassic name, PrettyUni uni, Pretty fun, Pretty ann)
  => PrettyBy (PrettyConfigClassic PrettyConfigName) (UnrestrictedProgram name uni fun ann)

deriving newtype instance
  (PrettyReadable name, PrettyUni uni, Pretty fun)
  => PrettyBy (PrettyConfigReadable PrettyConfigName) (UnrestrictedProgram name uni fun ann)

-- This instance does _not_ check for allowable builtins
instance
  (DecodeTerm name uni fun ann, uni `Everywhere` Flat)
  => Flat (UnrestrictedProgram name uni fun ann)
  where
  encode (UnrestrictedProgram p) = encodeProgram p
  decode =
    UnrestrictedProgram
      <$> decodeProgram
        (\uni -> bring (Proxy @Flat) uni decode)
        (const Nothing)
        (const Nothing)
        (const Nothing)

  size (UnrestrictedProgram p) = sizeProgram p
