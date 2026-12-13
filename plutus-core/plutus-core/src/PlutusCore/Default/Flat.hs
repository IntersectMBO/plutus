{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE ImpredicativeTypes #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# OPTIONS_GHC -O2 -Wno-orphans #-}

module PlutusCore.Default.Flat () where

import GHC.Exts qualified as GHC
import PlutusCore.DeBruijn (DeBruijn, FakeNamedDeBruijn, NamedDeBruijn)
import PlutusCore.Default (DefaultFun, DefaultUni)
import PlutusCore.Flat (Flat)
import PlutusCore.Name.Unique (Name)
import Universe (Closed)
import UntypedPlutusCore.Core.Instance.Flat (DecodeTerm (decodeTerm), decodeTermInline)

-- See Note [Passing specialized functions in class dictionaries].
instance DecodeTerm FakeNamedDeBruijn DefaultUni DefaultFun () where
  decodeTerm = GHC.inline decodeTermInline
  {-# NOINLINE decodeTerm #-}

-- We use @name@ to tell the instances apart. The ledger uses @FakeNamedDeBruijn@, so these
-- off-chain instances can leave @uni@, @fun@ and @ann@ polymorphic.
instance (Closed uni, Flat fun, Flat ann) => DecodeTerm Name uni fun ann
instance (Closed uni, Flat fun, Flat ann) => DecodeTerm DeBruijn uni fun ann
instance (Closed uni, Flat fun, Flat ann) => DecodeTerm NamedDeBruijn uni fun ann
