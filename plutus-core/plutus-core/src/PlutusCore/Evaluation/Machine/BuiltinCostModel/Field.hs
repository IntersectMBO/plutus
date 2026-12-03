{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TemplateHaskell #-}

module PlutusCore.Evaluation.Machine.BuiltinCostModel.Field where

import PlutusCore.Evaluation.Machine.BuiltinCostModel
import PlutusCore.Evaluation.Machine.BuiltinCostModel.A qualified as A
import PlutusCore.Evaluation.Machine.BuiltinCostModel.B qualified as B
import PlutusCore.Evaluation.Machine.BuiltinCostModel.C qualified as C
import PlutusCore.Evaluation.Machine.BuiltinCostModel.D qualified as D
import PlutusCore.Evaluation.Machine.BuiltinCostModel.E qualified as E
import PlutusCore.Evaluation.Machine.BuiltinCostModel.FieldTH (makeCostFields)
import PlutusCore.Evaluation.Machine.BuiltinCostModel.Template

import Barbies (bmap)

-- Each builtin refers to its own small record. A variant takes one projection,
-- so specializing a builtin only unfolds the shape that it actually uses.
data CostField model = CostField
  { projectCostField :: BuiltinCostModel -> CostingFun model
  , modelA :: CostingFunTemplate model
  , modelB :: CostingFunTemplate model
  , modelC :: CostingFunTemplate model
  , modelD :: CostingFunTemplate model
  , modelE :: CostingFunTemplate model
  }

$(makeCostFields ''BuiltinCostModelBase ''CostField 'CostField)

-- | The public, serializable model with the calibrated default coefficients.
defaultModel :: (forall model. CostField model -> CostingFunTemplate model) -> BuiltinCostModel
defaultModel select = bmap (\field -> fmap modelData (instantiate (select field) mempty)) costFields
