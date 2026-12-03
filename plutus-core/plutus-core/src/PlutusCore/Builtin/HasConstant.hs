{-# LANGUAGE ConstraintKinds #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE UnliftedDatatypes #-}

module PlutusCore.Builtin.HasConstant
  ( BuiltinError (..)
  , notAConstant
  , HasConstant (..)
  , Evaluated (..)
  , HasConstantIn
  , fromValueOf
  , fromValue
  ) where

import PlutusCore.Builtin.Result
import PlutusCore.Core
import PlutusCore.Evaluation.Machine.ExMemoryUsage
import PlutusCore.Name.Unique

import Universe

import Control.Monad.Except
import Data.Kind (Constraint)
import GHC.Exts (RuntimeRep (BoxedRep), TYPE, UnliftedType)

{- Note [Existence of HasConstant]
We don't really need 'HasConstant' and could get away with only having 'HasConstantIn', however
defining the latter directly as a @class@ instead of a type synonym in terms of the former is
detrimental to performance, see the comments in https://github.com/IntersectMBO/plutus/pull/4417

This is likely due to the same reason as in 'mkMachineVariantParameters',
see Note [The CostingPart constraint in mkMachineVariantParameters].
-}

-- See Note [Existence of HasConstant].
-- We name it @term@ rather than @val@, because various @Term@ (UPLC/TPLC/PIR) data types have
-- 'Constant'-like constructors too and we lift to / unlift from those in tests.
-- | Ensures that @term@ has a 'Constant'-like constructor to lift values to and unlift values from.
type HasConstant :: forall {l}. TYPE ('BoxedRep l) -> Constraint
class HasConstant term where
  -- Switching from 'MonadError' to 'Either' here gave us a speedup of 2-4%.
  {-| Unwrap from a 'Constant'-like constructor throwing an 'UnliftingError' if the provided
  @term@ is not a wrapped Haskell value. -}
  asConstant :: term -> Either BuiltinError (Some (ValueOf (UniOf term)))

  -- | Wrap a Haskell value as a @term@.
  fromConstant :: Some (ValueOf (UniOf term)) -> term

{-| Ensures that @term@ has a 'Constant'-like constructor to lift values to and unlift values from
and connects @term@ and its @uni@. -}
type HasConstantIn uni (term :: TYPE ('BoxedRep l)) = (UniOf term ~ uni, HasConstant term)

-- | Wrap a Haskell value (given its explicit type tag) as a @term@.
fromValueOf :: forall a term. HasConstant term => UniOf term (Esc a) -> a -> term
fromValueOf uni = fromConstant . someValueOf uni
{-# INLINE fromValueOf #-}

-- | Wrap a Haskell value (provided its type is in the universe) as a @term@.
fromValue :: forall a term. (HasConstant term, UniOf term `HasTermLevel` a) => a -> term
fromValue = fromValueOf knownUni
{-# INLINE fromValue #-}

instance HasConstant (Term TyName Name uni fun ()) where
  asConstant (Constant _ val) = pure val
  asConstant _ = throwError notAConstant

  fromConstant = Constant ()

-- | A lifted syntax tree passed to a builtin that expects an evaluated value.
data Evaluated a :: UnliftedType where
  Evaluated :: !a -> Evaluated a

type instance UniOf (Evaluated a) = UniOf a

instance HasConstant a => HasConstant (Evaluated a) where
  asConstant (Evaluated a) = asConstant a
  fromConstant c = Evaluated (fromConstant c)

instance ExMemoryUsage a => ExMemoryUsage (Evaluated a) where
  memoryUsage (Evaluated a) = memoryUsage a
