module PlutusTx.Builtins.V5
  ( module Builtins
  , chooseData
  , matchData
  , matchData'
  , mkValue
  , unsafeDataAsValue
  ) where

import PlutusCore.Data qualified as PLC
import PlutusTx.Builtins as Builtins hiding
  ( chooseData
  , matchData
  , matchData'
  , mkValue
  , unsafeDataAsValue
  )
import PlutusTx.Builtins.Internal qualified as BI
import Prelude qualified as Haskell

chooseData :: BuiltinData -> a -> a -> a -> a -> a -> a -> a
chooseData (BI.BuiltinData d) c m l i b v = case d of
  PLC.Constr {} -> c
  PLC.Map {} -> m
  PLC.List {} -> l
  PLC.I {} -> i
  PLC.B {} -> b
  PLC.V {} -> v
{-# OPAQUE chooseData #-}

mkValue :: BuiltinValue -> BuiltinData
mkValue (BI.BuiltinValue v) = BI.BuiltinData (PLC.V v)
{-# OPAQUE mkValue #-}

unsafeDataAsValue :: BuiltinData -> BuiltinValue
unsafeDataAsValue (BI.BuiltinData (PLC.V v)) = BI.BuiltinValue v
unsafeDataAsValue _ = Haskell.error "unValueData: expected Value constructor"
{-# OPAQUE unsafeDataAsValue #-}

matchData'
  :: BuiltinData
  -> (Integer -> BI.BuiltinList BuiltinData -> r)
  -> (BI.BuiltinList (BI.BuiltinPair BuiltinData BuiltinData) -> r)
  -> (BI.BuiltinList BuiltinData -> r)
  -> (Integer -> r)
  -> (BuiltinByteString -> r)
  -> (BuiltinValue -> r)
  -> r
-- See Note [Making arguments non-strict in case and match functions]
matchData' d ~constrCase ~mapCase ~listCase ~iCase ~bCase ~valueCase =
  chooseData
    d
    (\_ -> BI.casePair (BI.unsafeDataAsConstr d) (\l r -> constrCase l r))
    (\_ -> mapCase (BI.unsafeDataAsMap d))
    (\_ -> listCase (BI.unsafeDataAsList d))
    (\_ -> iCase (unsafeDataAsI d))
    (\_ -> bCase (unsafeDataAsB d))
    (\_ -> valueCase (unsafeDataAsValue d))
    ()
{-# INLINEABLE matchData' #-}

{-| Given a 'BuiltinData' value and matching functions for the six constructors,
applies the appropriate matcher to the arguments of the constructor and returns the result. -}
matchData
  :: BuiltinData
  -> (Integer -> [BuiltinData] -> r)
  -> ([(BuiltinData, BuiltinData)] -> r)
  -> ([BuiltinData] -> r)
  -> (Integer -> r)
  -> (BuiltinByteString -> r)
  -> (BuiltinValue -> r)
  -> r
-- See Note [Making arguments non-strict in case and match functions]
matchData d ~constrCase ~mapCase ~listCase ~iCase ~bCase ~valueCase =
  matchData'
    d
    (\i ds -> constrCase i (fromOpaque ds))
    (\ps -> mapCase (fromOpaque ps))
    (\ds -> listCase (fromOpaque ds))
    iCase
    bCase
    valueCase
{-# INLINEABLE matchData #-}
