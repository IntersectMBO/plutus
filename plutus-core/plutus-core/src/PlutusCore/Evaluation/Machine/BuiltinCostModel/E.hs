{-# LANGUAGE OverloadedStrings #-}

module PlutusCore.Evaluation.Machine.BuiltinCostModel.E (module Previous, shapeDivideInteger, shapeQuotientInteger, shapeRemainderInteger, shapeModInteger) where

import PlutusCore.Evaluation.Machine.BuiltinCostModel
import PlutusCore.Evaluation.Machine.BuiltinCostModel.D as Previous hiding
  ( shapeDivideInteger
  , shapeModInteger
  , shapeQuotientInteger
  , shapeRemainderInteger
  )
import PlutusCore.Evaluation.Machine.BuiltinCostModel.Template

shapeDivideInteger :: CostingFunTemplate ModelTwoArguments
shapeDivideInteger =
  Costing
    "divideInteger"
    ( diagonal
        ModelTwoArgumentsAboveAndBelowDiagonal
        85848
        (QuadraticXY ModelTwoArgumentsQuadraticInXAndY 85848 123203 1716 7305 57 960 (-900))
    )
    (Subtracted ModelTwoArgumentsSubtractedSizes 0 1 1)
{-# INLINE shapeDivideInteger #-}

shapeQuotientInteger :: CostingFunTemplate ModelTwoArguments
shapeQuotientInteger =
  Costing
    "quotientInteger"
    ( diagonal
        ModelTwoArgumentsConstAboveDiagonal
        85848
        (QuadraticXY ModelTwoArgumentsQuadraticInXAndY 85848 123203 1716 7305 57 960 (-900))
    )
    (Subtracted ModelTwoArgumentsSubtractedSizes 0 1 1)
{-# INLINE shapeQuotientInteger #-}

shapeRemainderInteger :: CostingFunTemplate ModelTwoArguments
shapeRemainderInteger =
  Costing
    "remainderInteger"
    ( diagonal
        ModelTwoArgumentsConstAboveDiagonal
        85848
        (QuadraticXY ModelTwoArgumentsQuadraticInXAndY 85848 123203 1716 7305 57 960 (-900))
    )
    (Linear ModelTwoArgumentsLinearInY 0 1)
{-# INLINE shapeRemainderInteger #-}

shapeModInteger :: CostingFunTemplate ModelTwoArguments
shapeModInteger =
  Costing
    "modInteger"
    ( diagonal
        ModelTwoArgumentsAboveAndBelowDiagonal
        85848
        (QuadraticXY ModelTwoArgumentsQuadraticInXAndY 85848 123203 1716 7305 57 960 (-900))
    )
    (Linear ModelTwoArgumentsLinearInY 0 1)
{-# INLINE shapeModInteger #-}
