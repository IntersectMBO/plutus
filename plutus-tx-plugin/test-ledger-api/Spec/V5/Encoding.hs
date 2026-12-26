{-# LANGUAGE DataKinds #-}
{-# LANGUAGE TemplateHaskell #-}
{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -fplugin Plinth.Plugin #-}
{-# OPTIONS_GHC -fplugin-opt Plinth.Plugin:builtin-semantics-variant=H #-}

module Spec.V5.Encoding (classify, decodeInteger) where

import PlutusTx qualified
import PlutusTx.Builtins.V5 qualified as B

classify :: PlutusTx.CompiledCode (B.BuiltinData -> Integer)
classify = $$(PlutusTx.compile [||\d -> B.chooseData d 0 1 2 3 4 5||])

decodeInteger :: PlutusTx.CompiledCode (B.BuiltinData -> Integer)
decodeInteger =
  $$( PlutusTx.compile
        [||
        \d -> case PlutusTx.fromBuiltinData @Integer d of
          Nothing -> -1
          Just n -> n
        ||]
    )
