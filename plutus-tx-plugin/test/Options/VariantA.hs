{-# LANGUAGE DataKinds #-}
{-# LANGUAGE TemplateHaskell #-}
{-# OPTIONS_GHC -fplugin Plinth.Plugin #-}
{-# OPTIONS_GHC -fplugin-opt Plinth.Plugin:builtin-semantics-variant=A #-}
{-# OPTIONS_GHC -fplugin-opt Plinth.Plugin:no-conservative-optimisation #-}

module Options.VariantA (outOfRangeCons) where

import PlutusTx.Builtins (BuiltinByteString, consByteString, emptyByteString)
import PlutusTx.Code (CompiledCode)
import PlutusTx.TH (compile)

outOfRangeCons :: CompiledCode BuiltinByteString
outOfRangeCons = $$(compile [||consByteString 256 emptyByteString||])
