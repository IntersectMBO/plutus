{-# LANGUAGE OverloadedStrings #-}

module PlutusCore.Evaluation.Machine.BuiltinCostModel.B
  ( module Previous
  , shapeAddInteger
  , shapeSubtractInteger
  , shapeMultiplyInteger
  , shapeDivideInteger
  , shapeQuotientInteger
  , shapeRemainderInteger
  , shapeModInteger
  , shapeEqualsInteger
  , shapeLessThanInteger
  , shapeLessThanEqualsInteger
  , shapeAppendByteString
  , shapeConsByteString
  , shapeSliceByteString
  , shapeLengthOfByteString
  , shapeIndexByteString
  , shapeEqualsByteString
  , shapeLessThanByteString
  , shapeLessThanEqualsByteString
  , shapeSha2_256
  , shapeSha3_256
  , shapeBlake2b_256
  , shapeVerifyEd25519Signature
  , shapeVerifyEcdsaSecp256k1Signature
  , shapeVerifySchnorrSecp256k1Signature
  , shapeAppendString
  , shapeEqualsString
  , shapeEncodeUtf8
  , shapeDecodeUtf8
  , shapeIfThenElse
  , shapeChooseUnit
  , shapeTrace
  , shapeFstPair
  , shapeSndPair
  , shapeChooseList
  , shapeMkCons
  , shapeHeadList
  , shapeTailList
  , shapeNullList
  , shapeChooseData
  , shapeConstrData
  , shapeMapData
  , shapeListData
  , shapeIData
  , shapeBData
  , shapeUnConstrData
  , shapeUnMapData
  , shapeUnListData
  , shapeUnIData
  , shapeUnBData
  , shapeEqualsData
  , shapeMkPairData
  , shapeMkNilData
  , shapeMkNilPairData
  , shapeSerialiseData
  ) where

import PlutusCore.Evaluation.Machine.BuiltinCostModel
import PlutusCore.Evaluation.Machine.BuiltinCostModel.A as Previous hiding
  ( shapeAddInteger
  , shapeAppendByteString
  , shapeAppendString
  , shapeBData
  , shapeBlake2b_256
  , shapeChooseData
  , shapeChooseList
  , shapeChooseUnit
  , shapeConsByteString
  , shapeConstrData
  , shapeDecodeUtf8
  , shapeDivideInteger
  , shapeEncodeUtf8
  , shapeEqualsByteString
  , shapeEqualsData
  , shapeEqualsInteger
  , shapeEqualsString
  , shapeFstPair
  , shapeHeadList
  , shapeIData
  , shapeIfThenElse
  , shapeIndexByteString
  , shapeLengthOfByteString
  , shapeLessThanByteString
  , shapeLessThanEqualsByteString
  , shapeLessThanEqualsInteger
  , shapeLessThanInteger
  , shapeListData
  , shapeMapData
  , shapeMkCons
  , shapeMkNilData
  , shapeMkNilPairData
  , shapeMkPairData
  , shapeModInteger
  , shapeMultiplyInteger
  , shapeNullList
  , shapeQuotientInteger
  , shapeRemainderInteger
  , shapeSerialiseData
  , shapeSha2_256
  , shapeSha3_256
  , shapeSliceByteString
  , shapeSndPair
  , shapeSubtractInteger
  , shapeTailList
  , shapeTrace
  , shapeUnBData
  , shapeUnConstrData
  , shapeUnIData
  , shapeUnListData
  , shapeUnMapData
  , shapeVerifyEcdsaSecp256k1Signature
  , shapeVerifyEd25519Signature
  , shapeVerifySchnorrSecp256k1Signature
  )
import PlutusCore.Evaluation.Machine.BuiltinCostModel.Template

shapeAddInteger :: CostingFunTemplate ModelTwoArguments
shapeAddInteger =
  Costing
    "addInteger"
    (Linear ModelTwoArgumentsMaxSize 100788 420)
    (Linear ModelTwoArgumentsMaxSize 1 1)
{-# INLINE shapeAddInteger #-}

shapeSubtractInteger :: CostingFunTemplate ModelTwoArguments
shapeSubtractInteger =
  Costing
    "subtractInteger"
    (Linear ModelTwoArgumentsMaxSize 100788 420)
    (Linear ModelTwoArgumentsMaxSize 1 1)
{-# INLINE shapeSubtractInteger #-}

shapeMultiplyInteger :: CostingFunTemplate ModelTwoArguments
shapeMultiplyInteger =
  Costing
    "multiplyInteger"
    (Linear ModelTwoArgumentsMultipliedSizes 90434 519)
    (Linear ModelTwoArgumentsAddedSizes 0 1)
{-# INLINE shapeMultiplyInteger #-}

shapeDivideInteger :: CostingFunTemplate ModelTwoArguments
shapeDivideInteger =
  Costing
    "divideInteger"
    ( diagonal
        ModelTwoArgumentsConstAboveDiagonal
        85848
        (Linear ModelTwoArgumentsMultipliedSizes 228465 122)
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
        (Linear ModelTwoArgumentsMultipliedSizes 228465 122)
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
        (Linear ModelTwoArgumentsMultipliedSizes 228465 122)
    )
    (Subtracted ModelTwoArgumentsSubtractedSizes 0 1 1)
{-# INLINE shapeRemainderInteger #-}

shapeModInteger :: CostingFunTemplate ModelTwoArguments
shapeModInteger =
  Costing
    "modInteger"
    ( diagonal
        ModelTwoArgumentsConstAboveDiagonal
        85848
        (Linear ModelTwoArgumentsMultipliedSizes 228465 122)
    )
    (Subtracted ModelTwoArgumentsSubtractedSizes 0 1 1)
{-# INLINE shapeModInteger #-}

shapeEqualsInteger :: CostingFunTemplate ModelTwoArguments
shapeEqualsInteger =
  Costing
    "equalsInteger"
    (Linear ModelTwoArgumentsMinSize 51775 558)
    (Constant ModelTwoArgumentsConstantCost 1)
{-# INLINE shapeEqualsInteger #-}

shapeLessThanInteger :: CostingFunTemplate ModelTwoArguments
shapeLessThanInteger =
  Costing
    "lessThanInteger"
    (Linear ModelTwoArgumentsMinSize 44749 541)
    (Constant ModelTwoArgumentsConstantCost 1)
{-# INLINE shapeLessThanInteger #-}

shapeLessThanEqualsInteger :: CostingFunTemplate ModelTwoArguments
shapeLessThanEqualsInteger =
  Costing
    "lessThanEqualsInteger"
    (Linear ModelTwoArgumentsMinSize 43285 552)
    (Constant ModelTwoArgumentsConstantCost 1)
{-# INLINE shapeLessThanEqualsInteger #-}

shapeAppendByteString :: CostingFunTemplate ModelTwoArguments
shapeAppendByteString =
  Costing
    "appendByteString"
    (Linear ModelTwoArgumentsAddedSizes 1000 173)
    (Linear ModelTwoArgumentsAddedSizes 0 1)
{-# INLINE shapeAppendByteString #-}

shapeConsByteString :: CostingFunTemplate ModelTwoArguments
shapeConsByteString =
  Costing
    "consByteString"
    (Linear ModelTwoArgumentsLinearInY 72010 178)
    (Linear ModelTwoArgumentsAddedSizes 0 1)
{-# INLINE shapeConsByteString #-}

shapeSliceByteString :: CostingFunTemplate ModelThreeArguments
shapeSliceByteString =
  Costing
    "sliceByteString"
    (Linear ModelThreeArgumentsLinearInZ 20467 1)
    (Linear ModelThreeArgumentsLinearInZ 4 0)
{-# INLINE shapeSliceByteString #-}

shapeLengthOfByteString :: CostingFunTemplate ModelOneArgument
shapeLengthOfByteString =
  Costing
    "lengthOfByteString"
    (Constant ModelOneArgumentConstantCost 22100)
    (Constant ModelOneArgumentConstantCost 10)
{-# INLINE shapeLengthOfByteString #-}

shapeIndexByteString :: CostingFunTemplate ModelTwoArguments
shapeIndexByteString =
  Costing
    "indexByteString"
    (Constant ModelTwoArgumentsConstantCost 13169)
    (Constant ModelTwoArgumentsConstantCost 4)
{-# INLINE shapeIndexByteString #-}

shapeEqualsByteString :: CostingFunTemplate ModelTwoArguments
shapeEqualsByteString =
  Costing
    "equalsByteString"
    (LinearOnDiagonal ModelTwoArgumentsLinearOnDiagonal 24548 29498 38)
    (Constant ModelTwoArgumentsConstantCost 1)
{-# INLINE shapeEqualsByteString #-}

shapeLessThanByteString :: CostingFunTemplate ModelTwoArguments
shapeLessThanByteString =
  Costing
    "lessThanByteString"
    (Linear ModelTwoArgumentsMinSize 28999 74)
    (Constant ModelTwoArgumentsConstantCost 1)
{-# INLINE shapeLessThanByteString #-}

shapeLessThanEqualsByteString :: CostingFunTemplate ModelTwoArguments
shapeLessThanEqualsByteString =
  Costing
    "lessThanEqualsByteString"
    (Linear ModelTwoArgumentsMinSize 28999 74)
    (Constant ModelTwoArgumentsConstantCost 1)
{-# INLINE shapeLessThanEqualsByteString #-}

shapeSha2_256 :: CostingFunTemplate ModelOneArgument
shapeSha2_256 =
  Costing
    "sha2_256"
    (Linear ModelOneArgumentLinearInX 270652 22588)
    (Constant ModelOneArgumentConstantCost 4)
{-# INLINE shapeSha2_256 #-}

shapeSha3_256 :: CostingFunTemplate ModelOneArgument
shapeSha3_256 =
  Costing
    "sha3_256"
    (Linear ModelOneArgumentLinearInX 1457325 64566)
    (Constant ModelOneArgumentConstantCost 4)
{-# INLINE shapeSha3_256 #-}

shapeBlake2b_256 :: CostingFunTemplate ModelOneArgument
shapeBlake2b_256 =
  Costing
    "blake2b_256"
    (Linear ModelOneArgumentLinearInX 201305 8356)
    (Constant ModelOneArgumentConstantCost 4)
{-# INLINE shapeBlake2b_256 #-}

shapeVerifyEd25519Signature :: CostingFunTemplate ModelThreeArguments
shapeVerifyEd25519Signature =
  Costing
    "verifyEd25519Signature"
    (Linear ModelThreeArgumentsLinearInY 53384111 14333)
    (Constant ModelThreeArgumentsConstantCost 10)
{-# INLINE shapeVerifyEd25519Signature #-}

shapeVerifyEcdsaSecp256k1Signature :: CostingFunTemplate ModelThreeArguments
shapeVerifyEcdsaSecp256k1Signature =
  Costing
    "verifyEcdsaSecp256k1Signature"
    (Constant ModelThreeArgumentsConstantCost 43053543)
    (Constant ModelThreeArgumentsConstantCost 10)
{-# INLINE shapeVerifyEcdsaSecp256k1Signature #-}

shapeVerifySchnorrSecp256k1Signature :: CostingFunTemplate ModelThreeArguments
shapeVerifySchnorrSecp256k1Signature =
  Costing
    "verifySchnorrSecp256k1Signature"
    (Linear ModelThreeArgumentsLinearInY 43574283 26308)
    (Constant ModelThreeArgumentsConstantCost 10)
{-# INLINE shapeVerifySchnorrSecp256k1Signature #-}

shapeAppendString :: CostingFunTemplate ModelTwoArguments
shapeAppendString =
  Costing
    "appendString"
    (Linear ModelTwoArgumentsAddedSizes 1000 59957)
    (Linear ModelTwoArgumentsAddedSizes 4 1)
{-# INLINE shapeAppendString #-}

shapeEqualsString :: CostingFunTemplate ModelTwoArguments
shapeEqualsString =
  Costing
    "equalsString"
    (LinearOnDiagonal ModelTwoArgumentsLinearOnDiagonal 39184 1000 60594)
    (Constant ModelTwoArgumentsConstantCost 1)
{-# INLINE shapeEqualsString #-}

shapeEncodeUtf8 :: CostingFunTemplate ModelOneArgument
shapeEncodeUtf8 =
  Costing
    "encodeUtf8"
    (Linear ModelOneArgumentLinearInX 1000 42921)
    (Linear ModelOneArgumentLinearInX 4 2)
{-# INLINE shapeEncodeUtf8 #-}

shapeDecodeUtf8 :: CostingFunTemplate ModelOneArgument
shapeDecodeUtf8 =
  Costing
    "decodeUtf8"
    (Linear ModelOneArgumentLinearInX 91189 769)
    (Linear ModelOneArgumentLinearInX 4 2)
{-# INLINE shapeDecodeUtf8 #-}

shapeIfThenElse :: CostingFunTemplate ModelThreeArguments
shapeIfThenElse =
  Costing
    "ifThenElse"
    (Constant ModelThreeArgumentsConstantCost 76049)
    (Constant ModelThreeArgumentsConstantCost 1)
{-# INLINE shapeIfThenElse #-}

shapeChooseUnit :: CostingFunTemplate ModelTwoArguments
shapeChooseUnit =
  Costing
    "chooseUnit"
    (Constant ModelTwoArgumentsConstantCost 61462)
    (Constant ModelTwoArgumentsConstantCost 4)
{-# INLINE shapeChooseUnit #-}

shapeTrace :: CostingFunTemplate ModelTwoArguments
shapeTrace =
  Costing
    "trace"
    (Constant ModelTwoArgumentsConstantCost 59498)
    (Constant ModelTwoArgumentsConstantCost 32)
{-# INLINE shapeTrace #-}

shapeFstPair :: CostingFunTemplate ModelOneArgument
shapeFstPair =
  Costing
    "fstPair"
    (Constant ModelOneArgumentConstantCost 141895)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeFstPair #-}

shapeSndPair :: CostingFunTemplate ModelOneArgument
shapeSndPair =
  Costing
    "sndPair"
    (Constant ModelOneArgumentConstantCost 141992)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeSndPair #-}

shapeChooseList :: CostingFunTemplate ModelThreeArguments
shapeChooseList =
  Costing
    "chooseList"
    (Constant ModelThreeArgumentsConstantCost 132994)
    (Constant ModelThreeArgumentsConstantCost 32)
{-# INLINE shapeChooseList #-}

shapeMkCons :: CostingFunTemplate ModelTwoArguments
shapeMkCons =
  Costing
    "mkCons"
    (Constant ModelTwoArgumentsConstantCost 72362)
    (Constant ModelTwoArgumentsConstantCost 32)
{-# INLINE shapeMkCons #-}

shapeHeadList :: CostingFunTemplate ModelOneArgument
shapeHeadList =
  Costing
    "headList"
    (Constant ModelOneArgumentConstantCost 83150)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeHeadList #-}

shapeTailList :: CostingFunTemplate ModelOneArgument
shapeTailList =
  Costing
    "tailList"
    (Constant ModelOneArgumentConstantCost 81663)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeTailList #-}

shapeNullList :: CostingFunTemplate ModelOneArgument
shapeNullList =
  Costing
    "nullList"
    (Constant ModelOneArgumentConstantCost 74433)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeNullList #-}

shapeChooseData :: CostingFunTemplate ModelSixArguments
shapeChooseData =
  Costing
    "chooseData"
    (Constant ModelSixArgumentsConstantCost 94375)
    (Constant ModelSixArgumentsConstantCost 32)
{-# INLINE shapeChooseData #-}

shapeConstrData :: CostingFunTemplate ModelTwoArguments
shapeConstrData =
  Costing
    "constrData"
    (Constant ModelTwoArgumentsConstantCost 22151)
    (Constant ModelTwoArgumentsConstantCost 32)
{-# INLINE shapeConstrData #-}

shapeMapData :: CostingFunTemplate ModelOneArgument
shapeMapData =
  Costing
    "mapData"
    (Constant ModelOneArgumentConstantCost 68246)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeMapData #-}

shapeListData :: CostingFunTemplate ModelOneArgument
shapeListData =
  Costing
    "listData"
    (Constant ModelOneArgumentConstantCost 33852)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeListData #-}

shapeIData :: CostingFunTemplate ModelOneArgument
shapeIData =
  Costing
    "iData"
    (Constant ModelOneArgumentConstantCost 15299)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeIData #-}

shapeBData :: CostingFunTemplate ModelOneArgument
shapeBData =
  Costing
    "bData"
    (Constant ModelOneArgumentConstantCost 11183)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeBData #-}

shapeUnConstrData :: CostingFunTemplate ModelOneArgument
shapeUnConstrData =
  Costing
    "unConstrData"
    (Constant ModelOneArgumentConstantCost 24588)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeUnConstrData #-}

shapeUnMapData :: CostingFunTemplate ModelOneArgument
shapeUnMapData =
  Costing
    "unMapData"
    (Constant ModelOneArgumentConstantCost 24623)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeUnMapData #-}

shapeUnListData :: CostingFunTemplate ModelOneArgument
shapeUnListData =
  Costing
    "unListData"
    (Constant ModelOneArgumentConstantCost 25933)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeUnListData #-}

shapeUnIData :: CostingFunTemplate ModelOneArgument
shapeUnIData =
  Costing
    "unIData"
    (Constant ModelOneArgumentConstantCost 20744)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeUnIData #-}

shapeUnBData :: CostingFunTemplate ModelOneArgument
shapeUnBData =
  Costing
    "unBData"
    (Constant ModelOneArgumentConstantCost 20142)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeUnBData #-}

shapeEqualsData :: CostingFunTemplate ModelTwoArguments
shapeEqualsData =
  Costing
    "equalsData"
    (Linear ModelTwoArgumentsMinSize 898148 27279)
    (Constant ModelTwoArgumentsConstantCost 1)
{-# INLINE shapeEqualsData #-}

shapeMkPairData :: CostingFunTemplate ModelTwoArguments
shapeMkPairData =
  Costing
    "mkPairData"
    (Constant ModelTwoArgumentsConstantCost 11546)
    (Constant ModelTwoArgumentsConstantCost 32)
{-# INLINE shapeMkPairData #-}

shapeMkNilData :: CostingFunTemplate ModelOneArgument
shapeMkNilData =
  Costing
    "mkNilData"
    (Constant ModelOneArgumentConstantCost 7243)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeMkNilData #-}

shapeMkNilPairData :: CostingFunTemplate ModelOneArgument
shapeMkNilPairData =
  Costing
    "mkNilPairData"
    (Constant ModelOneArgumentConstantCost 7391)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeMkNilPairData #-}

shapeSerialiseData :: CostingFunTemplate ModelOneArgument
shapeSerialiseData =
  Costing
    "serialiseData"
    (Linear ModelOneArgumentLinearInX 955506 213312)
    (Linear ModelOneArgumentLinearInX 0 2)
{-# INLINE shapeSerialiseData #-}
