{-# LANGUAGE OverloadedStrings #-}

module PlutusCore.Evaluation.Machine.BuiltinCostModel.D (module Previous, shapeDivideInteger, shapeRemainderInteger, shapeModInteger, shapeEqualsByteString) where

import PlutusCore.Evaluation.Machine.BuiltinCostModel
import PlutusCore.Evaluation.Machine.BuiltinCostModel.B as Previous hiding
  ( shapeDivideInteger
  , shapeEqualsByteString
  , shapeModInteger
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
        (Linear ModelTwoArgumentsMultipliedSizes 228465 122)
    )
    (Subtracted ModelTwoArgumentsSubtractedSizes 0 1 1)
{-# INLINE shapeDivideInteger #-}

shapeRemainderInteger :: CostingFunTemplate ModelTwoArguments
shapeRemainderInteger =
  Costing
    "remainderInteger"
    ( diagonal
        ModelTwoArgumentsConstAboveDiagonal
        85848
        (Linear ModelTwoArgumentsMultipliedSizes 228465 122)
    )
    (Subtracted ModelTwoArgumentsLinearInY2 0 1 1)
{-# INLINE shapeRemainderInteger #-}

shapeModInteger :: CostingFunTemplate ModelTwoArguments
shapeModInteger =
  Costing
    "modInteger"
    ( diagonal
        ModelTwoArgumentsAboveAndBelowDiagonal
        85848
        (Linear ModelTwoArgumentsMultipliedSizes 228465 122)
    )
    (Subtracted ModelTwoArgumentsLinearInY2 0 1 1)
{-# INLINE shapeModInteger #-}

shapeEqualsByteString :: CostingFunTemplate ModelTwoArguments
shapeEqualsByteString =
  Costing
    "equalsByteString"
    (LinearOnDiagonal ModelTwoArgumentsLinearOnDiagonal 30623 28755 75)
    (Constant ModelTwoArgumentsConstantCost 1)
{-# INLINE shapeEqualsByteString #-}
