module PlutusTx.IsData.Match (matchDataMaybe) where

import PlutusTx.Builtins.Internal qualified as BI
import PlutusTx.Builtins.V5
  ( BuiltinByteString
  , BuiltinData
  , Integer
  , chooseData
  , unsafeDataAsB
  , unsafeDataAsI
  )
import Prelude (Maybe (..))

matchDataMaybe
  :: BuiltinData
  -> (Integer -> BI.BuiltinList BuiltinData -> Maybe r)
  -> (BI.BuiltinList (BI.BuiltinPair BuiltinData BuiltinData) -> Maybe r)
  -> (BI.BuiltinList BuiltinData -> Maybe r)
  -> (Integer -> Maybe r)
  -> (BuiltinByteString -> Maybe r)
  -> Maybe r
-- See Note [Making arguments non-strict in case and match functions]
matchDataMaybe d ~constrCase ~mapCase ~listCase ~iCase ~bCase =
  chooseData
    d
    (\_ -> BI.casePair (BI.unsafeDataAsConstr d) (\l r -> constrCase l r))
    (\_ -> mapCase (BI.unsafeDataAsMap d))
    (\_ -> listCase (BI.unsafeDataAsList d))
    (\_ -> iCase (unsafeDataAsI d))
    (\_ -> bCase (unsafeDataAsB d))
    (\_ -> Nothing)
    ()
{-# INLINEABLE matchDataMaybe #-}
