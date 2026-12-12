{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE StrictData #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE UnboxedTuples #-}

module PlutusCore.Builtin.Runtime
  ( BuiltinRuntime (..)
  , BuiltinCostedResult
  , BuiltinsRuntime (..)
  , builtinRuntimeFailure
  , lookupBuiltin
  ) where

import PlutusPrelude

import PlutusCore.Builtin.KnownType
import PlutusCore.Evaluation.Machine.ExBudgetStream

import Control.DeepSeq
import Control.Monad.Except (throwError)
import NoThunks.Class

-- | A partial builtin application. Only supplying the final term argument produces a result.
data BuiltinRuntime val
  = BuiltinExpectArgument (val -> BuiltinRuntime val)
  | BuiltinExpectForce (BuiltinRuntime val)
  | BuiltinExpectFinalArgument (val -> BuiltinCostedResult val)

{-| The final argument returns the budget stream and the suspended result directly.
The evaluator spends the stream before forcing the result. -}
type BuiltinCostedResult val = (# ExBudgetStream, BuiltinResult val #)

instance NoThunks (BuiltinRuntime val) where
  wNoThunks ctx = \case
    BuiltinExpectArgument f -> noThunks ctx f
    BuiltinExpectForce runtime -> noThunks ctx runtime
    -- The standard function instance checks WHNF and requires a lifted return type.
    BuiltinExpectFinalArgument f -> noThunks ctx (OnlyCheckWhnfNamed @"->" f)

  showTypeOf = const "PlutusCore.Builtin.Runtime.BuiltinRuntime"

instance NFData (BuiltinRuntime val) where
  -- 'BuiltinRuntime' is strict (verified by the 'NoThunks' tests), hence we only need to force
  -- this to WHNF to get it forced to NF.
  rnf = rwhnf

{- Note [DO NOT newtype-wrap functions]
If you put a functional type into a @newtype@ rather than strict @data@, the GHC optimizer will be
able to see through it and will feel compelled to rearrange lambdas and case-expressions as it sees
fit, which it often does incorrectly due to @-fpedantic-bottoms@ not being enabled by default.

We've had a very confusing case of GHC turning

    case y of
        y' -> \x -> z

into

    \x -> case y of
        y' -> z

and ruining carefully set up optimizations
(see https://github.com/IntersectMBO/plutus/pull/4914#issuecomment-1396306606).

Even strict @data@ is slower than @newtype@, but in practice GHC is going to
worker-wrapper-transform such code making it as efficient as the @newtype@ version.

So you should never newtype-wrap functions, use strict @data@ instead.
-}

-- See Note [DO NOT newtype-wrap functions].
{-| A @data@ wrapper around a function returning the 'BuiltinRuntime' of a built-in function.

In order for lookups to be efficient the 'BuiltinRuntime's need to be cached, i.e. pulled out
of the function statically. See 'makeBuiltinMeaning' for how we achieve that. -}
data BuiltinsRuntime fun val = BuiltinsRuntime
  { unBuiltinsRuntime :: fun -> BuiltinRuntime val
  }

instance (Bounded fun, Enum fun) => NFData (BuiltinsRuntime fun val) where
  -- Force every 'BuiltinRuntime' stored in the environment.
  rnf (BuiltinsRuntime env) = foldr (\fun res -> env fun `seq` res) () enumerate

instance (Bounded fun, Enum fun) => NoThunks (BuiltinsRuntime fun val) where
  -- Ensure that every 'BuiltinRuntime' doesn't contain thunks after forcing it initially
  -- (we can't avoid the initial forcing, because we can't lookup the 'BuiltinRuntime' without
  -- forcing it, see https://stackoverflow.com/q/63441862).
  wNoThunks ctx (BuiltinsRuntime env) = allNoThunks $ map (wNoThunks ctx . env) enumerate
  showTypeOf = const "PlutusCore.Builtin.Runtime.BuiltinsRuntime"

builtinRuntimeFailure :: BuiltinError -> BuiltinCostedResult val
builtinRuntimeFailure err =
  let !budget = ExBudgetLast mempty
   in (# budget, throwError err #)
-- See Note [INLINE and OPAQUE on error-related definitions].
{-# OPAQUE builtinRuntimeFailure #-}

-- | Look up the runtime info of a built-in function during evaluation.
lookupBuiltin :: fun -> BuiltinsRuntime fun val -> BuiltinRuntime val
lookupBuiltin fun (BuiltinsRuntime env) = env fun
{-# INLINE lookupBuiltin #-}
