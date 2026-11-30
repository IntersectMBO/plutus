{-# LANGUAGE ConstraintKinds #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}

module PlutusCore.Builtin.HasConstant
  ( BuiltinError (..)
  , UnliftingEvaluationError (..)
  , notAConstant
  , HasConstant (..)
  , HasConstantIn
  , fromValueOf
  , fromValue
  ) where

import PlutusCore.Builtin.Result
import PlutusCore.Core
import PlutusCore.Name.Unique

import Universe

import Control.Monad.Except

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
class HasConstant term where
  -- Switching from 'MonadError' to 'Either' here gave us a speedup of 2-4%.
  {-| Unwrap the Haskell value from a 'Constant'-like constructor. Return an unlifting error if
  the @term@ has a different constructor. -}
  asConstant :: term -> Either UnliftingEvaluationError (Some (ValueOf (UniOf term)))

  -- | Wrap a Haskell value as a @term@.
  fromConstant :: Some (ValueOf (UniOf term)) -> term

{-| Ensures that @term@ has a 'Constant'-like constructor to lift values to and unlift values from
and connects @term@ and its @uni@. -}
type HasConstantIn uni term = (UniOf term ~ uni, HasConstant term)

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
