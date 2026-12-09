{-# LANGUAGE MultiParamTypeClasses #-}
{-# OPTIONS_GHC -O2 -Wno-orphans #-}

module PlutusCore.Default.Flat () where

import PlutusCore.DeBruijn (FakeNamedDeBruijn)
import PlutusCore.Default (DefaultFun, DefaultUni)
import UntypedPlutusCore.Core.Instance.Flat (DecodeTerm (decodeTerm), decodeTermWorker)

-- The ledger decodes names as 'FakeNamedDeBruijn' and stores no annotations.
-- Using the worker directly lets GHC specialize the loop to the ledger's program type.
instance DecodeTerm FakeNamedDeBruijn DefaultUni DefaultFun () where
  decodeTerm = decodeTermWorker
