{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE TemplateHaskell #-}

-- TODO: Extend this to handle the different variants of the cost model

{-| A program to parse a JSON representation of costing functions for Plutus Core
   builtins and and produce a simple cost model which can be used from Agda and other
   executables -}
module PlutusCore.Evaluation.Machine.SimpleBuiltinCostModel
  ( BuiltinCostMap
  , BuiltinCostKeyMap
  , toSimpleBuiltinCostModel
  , defaultSimpleBuiltinCostModel
  ) where

import Data.Aeson (Result (..), fromJSON, toJSON)
import Data.Aeson.Key as Key (toText)
import Data.Aeson.KeyMap qualified as KeyMap
import Data.Bifunctor
import Data.Text (Text, replace)
import Language.Haskell.TH.Syntax (examineCode, liftCode, liftTyped)
import PlutusCore.Evaluation.Machine.BuiltinCostModel.Field (defaultModel, modelC)
import PlutusCore.Evaluation.Machine.CostingFun.SimpleJSON

type BuiltinCostMap = [(Text, CpuAndMemoryModel)]
type BuiltinCostKeyMap = KeyMap.KeyMap CpuAndMemoryModel

{-| The default builtin cost map.
TODO: maybe we should take account of the semantic variant here. -}
defaultBuiltinCostKeyMap :: BuiltinCostKeyMap
defaultBuiltinCostKeyMap =
  -- Agda has historically used variant C. Check its simpler representation
  -- against the Haskell model at compile time.
  $$( liftCode $ case fromJSON (toJSON (defaultModel modelC)) of
        Error message -> fail message
        Success model -> examineCode (liftTyped model)
    )

-- replace underscores _ by dashes -
builtinName :: Text -> Text
builtinName = replace "_" "-"

toSimpleBuiltinCostModel :: BuiltinCostKeyMap -> BuiltinCostMap
toSimpleBuiltinCostModel m = map (first (builtinName . toText)) (KeyMap.toList m)

defaultSimpleBuiltinCostModel :: BuiltinCostMap
defaultSimpleBuiltinCostModel = toSimpleBuiltinCostModel defaultBuiltinCostKeyMap
