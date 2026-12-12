{-# LANGUAGE MultiParamTypeClasses #-}
{-# OPTIONS_GHC -O2 -Wno-orphans #-}

module PlutusCore.Default.Flat () where

import PlutusCore.DeBruijn (FakeNamedDeBruijn)
import PlutusCore.Default (DefaultFun, DefaultUni)
import UntypedPlutusCore.Core.Instance.Flat (DecodeTerm (decodeTerm), decodeTermWorker)

-- See Note [Passing specialized functions in class dictionaries].
instance DecodeTerm FakeNamedDeBruijn DefaultUni DefaultFun () where
  decodeTerm = decodeTermWorker
