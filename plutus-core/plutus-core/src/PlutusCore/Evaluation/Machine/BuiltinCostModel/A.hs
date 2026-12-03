{-# LANGUAGE OverloadedStrings #-}

module PlutusCore.Evaluation.Machine.BuiltinCostModel.A where

import PlutusCore.Evaluation.Machine.BuiltinCostModel
import PlutusCore.Evaluation.Machine.BuiltinCostModel.Template

shapeAddInteger :: CostingFunTemplate ModelTwoArguments
shapeAddInteger =
  Costing
    "addInteger"
    (Linear ModelTwoArgumentsMaxSize 205665 812)
    (Linear ModelTwoArgumentsMaxSize 1 1)
{-# INLINE shapeAddInteger #-}

shapeSubtractInteger :: CostingFunTemplate ModelTwoArguments
shapeSubtractInteger =
  Costing
    "subtractInteger"
    (Linear ModelTwoArgumentsMaxSize 205665 812)
    (Linear ModelTwoArgumentsMaxSize 1 1)
{-# INLINE shapeSubtractInteger #-}

shapeMultiplyInteger :: CostingFunTemplate ModelTwoArguments
shapeMultiplyInteger =
  Costing
    "multiplyInteger"
    (Linear ModelTwoArgumentsAddedSizes 69522 11687)
    (Linear ModelTwoArgumentsAddedSizes 0 1)
{-# INLINE shapeMultiplyInteger #-}

shapeDivideInteger :: CostingFunTemplate ModelTwoArguments
shapeDivideInteger =
  Costing
    "divideInteger"
    ( diagonal
        ModelTwoArgumentsConstAboveDiagonal
        196500
        (Linear ModelTwoArgumentsMultipliedSizes 453240 220)
    )
    (Subtracted ModelTwoArgumentsSubtractedSizes 0 1 1)
{-# INLINE shapeDivideInteger #-}

shapeQuotientInteger :: CostingFunTemplate ModelTwoArguments
shapeQuotientInteger =
  Costing
    "quotientInteger"
    ( diagonal
        ModelTwoArgumentsConstAboveDiagonal
        196500
        (Linear ModelTwoArgumentsMultipliedSizes 453240 220)
    )
    (Subtracted ModelTwoArgumentsSubtractedSizes 0 1 1)
{-# INLINE shapeQuotientInteger #-}

shapeRemainderInteger :: CostingFunTemplate ModelTwoArguments
shapeRemainderInteger =
  Costing
    "remainderInteger"
    ( diagonal
        ModelTwoArgumentsConstAboveDiagonal
        196500
        (Linear ModelTwoArgumentsMultipliedSizes 453240 220)
    )
    (Subtracted ModelTwoArgumentsSubtractedSizes 0 1 1)
{-# INLINE shapeRemainderInteger #-}

shapeModInteger :: CostingFunTemplate ModelTwoArguments
shapeModInteger =
  Costing
    "modInteger"
    ( diagonal
        ModelTwoArgumentsConstAboveDiagonal
        196500
        (Linear ModelTwoArgumentsMultipliedSizes 453240 220)
    )
    (Subtracted ModelTwoArgumentsSubtractedSizes 0 1 1)
{-# INLINE shapeModInteger #-}

shapeEqualsInteger :: CostingFunTemplate ModelTwoArguments
shapeEqualsInteger =
  Costing
    "equalsInteger"
    (Linear ModelTwoArgumentsMinSize 208512 421)
    (Constant ModelTwoArgumentsConstantCost 1)
{-# INLINE shapeEqualsInteger #-}

shapeLessThanInteger :: CostingFunTemplate ModelTwoArguments
shapeLessThanInteger =
  Costing
    "lessThanInteger"
    (Linear ModelTwoArgumentsMinSize 208896 511)
    (Constant ModelTwoArgumentsConstantCost 1)
{-# INLINE shapeLessThanInteger #-}

shapeLessThanEqualsInteger :: CostingFunTemplate ModelTwoArguments
shapeLessThanEqualsInteger =
  Costing
    "lessThanEqualsInteger"
    (Linear ModelTwoArgumentsMinSize 204924 473)
    (Constant ModelTwoArgumentsConstantCost 1)
{-# INLINE shapeLessThanEqualsInteger #-}

shapeAppendByteString :: CostingFunTemplate ModelTwoArguments
shapeAppendByteString =
  Costing
    "appendByteString"
    (Linear ModelTwoArgumentsAddedSizes 1000 571)
    (Linear ModelTwoArgumentsAddedSizes 0 1)
{-# INLINE shapeAppendByteString #-}

shapeConsByteString :: CostingFunTemplate ModelTwoArguments
shapeConsByteString =
  Costing
    "consByteString"
    (Linear ModelTwoArgumentsLinearInY 221973 511)
    (Linear ModelTwoArgumentsAddedSizes 0 1)
{-# INLINE shapeConsByteString #-}

shapeSliceByteString :: CostingFunTemplate ModelThreeArguments
shapeSliceByteString =
  Costing
    "sliceByteString"
    (Linear ModelThreeArgumentsLinearInZ 265318 0)
    (Linear ModelThreeArgumentsLinearInZ 4 0)
{-# INLINE shapeSliceByteString #-}

shapeLengthOfByteString :: CostingFunTemplate ModelOneArgument
shapeLengthOfByteString =
  Costing
    "lengthOfByteString"
    (Constant ModelOneArgumentConstantCost 1000)
    (Constant ModelOneArgumentConstantCost 10)
{-# INLINE shapeLengthOfByteString #-}

shapeIndexByteString :: CostingFunTemplate ModelTwoArguments
shapeIndexByteString =
  Costing
    "indexByteString"
    (Constant ModelTwoArgumentsConstantCost 57667)
    (Constant ModelTwoArgumentsConstantCost 4)
{-# INLINE shapeIndexByteString #-}

shapeEqualsByteString :: CostingFunTemplate ModelTwoArguments
shapeEqualsByteString =
  Costing
    "equalsByteString"
    (LinearOnDiagonal ModelTwoArgumentsLinearOnDiagonal 245000 216773 62)
    (Constant ModelTwoArgumentsConstantCost 1)
{-# INLINE shapeEqualsByteString #-}

shapeLessThanByteString :: CostingFunTemplate ModelTwoArguments
shapeLessThanByteString =
  Costing
    "lessThanByteString"
    (Linear ModelTwoArgumentsMinSize 197145 156)
    (Constant ModelTwoArgumentsConstantCost 1)
{-# INLINE shapeLessThanByteString #-}

shapeLessThanEqualsByteString :: CostingFunTemplate ModelTwoArguments
shapeLessThanEqualsByteString =
  Costing
    "lessThanEqualsByteString"
    (Linear ModelTwoArgumentsMinSize 197145 156)
    (Constant ModelTwoArgumentsConstantCost 1)
{-# INLINE shapeLessThanEqualsByteString #-}

shapeSha2_256 :: CostingFunTemplate ModelOneArgument
shapeSha2_256 =
  Costing
    "sha2_256"
    (Linear ModelOneArgumentLinearInX 806990 30482)
    (Constant ModelOneArgumentConstantCost 4)
{-# INLINE shapeSha2_256 #-}

shapeSha3_256 :: CostingFunTemplate ModelOneArgument
shapeSha3_256 =
  Costing
    "sha3_256"
    (Linear ModelOneArgumentLinearInX 1927926 82523)
    (Constant ModelOneArgumentConstantCost 4)
{-# INLINE shapeSha3_256 #-}

shapeBlake2b_256 :: CostingFunTemplate ModelOneArgument
shapeBlake2b_256 =
  Costing
    "blake2b_256"
    (Linear ModelOneArgumentLinearInX 117366 10475)
    (Constant ModelOneArgumentConstantCost 4)
{-# INLINE shapeBlake2b_256 #-}

shapeVerifyEd25519Signature :: CostingFunTemplate ModelThreeArguments
shapeVerifyEd25519Signature =
  Costing
    "verifyEd25519Signature"
    (Linear ModelThreeArgumentsLinearInZ 57996947 18975)
    (Constant ModelThreeArgumentsConstantCost 10)
{-# INLINE shapeVerifyEd25519Signature #-}

shapeVerifyEcdsaSecp256k1Signature :: CostingFunTemplate ModelThreeArguments
shapeVerifyEcdsaSecp256k1Signature =
  Costing
    "verifyEcdsaSecp256k1Signature"
    (Constant ModelThreeArgumentsConstantCost 35190005)
    (Constant ModelThreeArgumentsConstantCost 10)
{-# INLINE shapeVerifyEcdsaSecp256k1Signature #-}

shapeVerifySchnorrSecp256k1Signature :: CostingFunTemplate ModelThreeArguments
shapeVerifySchnorrSecp256k1Signature =
  Costing
    "verifySchnorrSecp256k1Signature"
    (Linear ModelThreeArgumentsLinearInY 39121781 32260)
    (Constant ModelThreeArgumentsConstantCost 10)
{-# INLINE shapeVerifySchnorrSecp256k1Signature #-}

shapeAppendString :: CostingFunTemplate ModelTwoArguments
shapeAppendString =
  Costing
    "appendString"
    (Linear ModelTwoArgumentsAddedSizes 1000 24177)
    (Linear ModelTwoArgumentsAddedSizes 4 1)
{-# INLINE shapeAppendString #-}

shapeEqualsString :: CostingFunTemplate ModelTwoArguments
shapeEqualsString =
  Costing
    "equalsString"
    (LinearOnDiagonal ModelTwoArgumentsLinearOnDiagonal 187000 1000 52998)
    (Constant ModelTwoArgumentsConstantCost 1)
{-# INLINE shapeEqualsString #-}

shapeEncodeUtf8 :: CostingFunTemplate ModelOneArgument
shapeEncodeUtf8 =
  Costing
    "encodeUtf8"
    (Linear ModelOneArgumentLinearInX 1000 28662)
    (Linear ModelOneArgumentLinearInX 4 2)
{-# INLINE shapeEncodeUtf8 #-}

shapeDecodeUtf8 :: CostingFunTemplate ModelOneArgument
shapeDecodeUtf8 =
  Costing
    "decodeUtf8"
    (Linear ModelOneArgumentLinearInX 497525 14068)
    (Linear ModelOneArgumentLinearInX 4 2)
{-# INLINE shapeDecodeUtf8 #-}

shapeIfThenElse :: CostingFunTemplate ModelThreeArguments
shapeIfThenElse =
  Costing
    "ifThenElse"
    (Constant ModelThreeArgumentsConstantCost 80556)
    (Constant ModelThreeArgumentsConstantCost 1)
{-# INLINE shapeIfThenElse #-}

shapeChooseUnit :: CostingFunTemplate ModelTwoArguments
shapeChooseUnit =
  Costing
    "chooseUnit"
    (Constant ModelTwoArgumentsConstantCost 46417)
    (Constant ModelTwoArgumentsConstantCost 4)
{-# INLINE shapeChooseUnit #-}

shapeTrace :: CostingFunTemplate ModelTwoArguments
shapeTrace =
  Costing
    "trace"
    (Constant ModelTwoArgumentsConstantCost 212342)
    (Constant ModelTwoArgumentsConstantCost 32)
{-# INLINE shapeTrace #-}

shapeFstPair :: CostingFunTemplate ModelOneArgument
shapeFstPair =
  Costing
    "fstPair"
    (Constant ModelOneArgumentConstantCost 80436)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeFstPair #-}

shapeSndPair :: CostingFunTemplate ModelOneArgument
shapeSndPair =
  Costing
    "sndPair"
    (Constant ModelOneArgumentConstantCost 85931)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeSndPair #-}

shapeChooseList :: CostingFunTemplate ModelThreeArguments
shapeChooseList =
  Costing
    "chooseList"
    (Constant ModelThreeArgumentsConstantCost 175354)
    (Constant ModelThreeArgumentsConstantCost 32)
{-# INLINE shapeChooseList #-}

shapeMkCons :: CostingFunTemplate ModelTwoArguments
shapeMkCons =
  Costing
    "mkCons"
    (Constant ModelTwoArgumentsConstantCost 65493)
    (Constant ModelTwoArgumentsConstantCost 32)
{-# INLINE shapeMkCons #-}

shapeHeadList :: CostingFunTemplate ModelOneArgument
shapeHeadList =
  Costing
    "headList"
    (Constant ModelOneArgumentConstantCost 43249)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeHeadList #-}

shapeTailList :: CostingFunTemplate ModelOneArgument
shapeTailList =
  Costing
    "tailList"
    (Constant ModelOneArgumentConstantCost 41182)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeTailList #-}

shapeNullList :: CostingFunTemplate ModelOneArgument
shapeNullList =
  Costing
    "nullList"
    (Constant ModelOneArgumentConstantCost 60091)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeNullList #-}

shapeChooseData :: CostingFunTemplate ModelSixArguments
shapeChooseData =
  Costing
    "chooseData"
    (Constant ModelSixArgumentsConstantCost 19537)
    (Constant ModelSixArgumentsConstantCost 32)
{-# INLINE shapeChooseData #-}

shapeConstrData :: CostingFunTemplate ModelTwoArguments
shapeConstrData =
  Costing
    "constrData"
    (Constant ModelTwoArgumentsConstantCost 89141)
    (Constant ModelTwoArgumentsConstantCost 32)
{-# INLINE shapeConstrData #-}

shapeMapData :: CostingFunTemplate ModelOneArgument
shapeMapData =
  Costing
    "mapData"
    (Constant ModelOneArgumentConstantCost 64832)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeMapData #-}

shapeListData :: CostingFunTemplate ModelOneArgument
shapeListData =
  Costing
    "listData"
    (Constant ModelOneArgumentConstantCost 52467)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeListData #-}

shapeIData :: CostingFunTemplate ModelOneArgument
shapeIData =
  Costing
    "iData"
    (Constant ModelOneArgumentConstantCost 1000)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeIData #-}

shapeBData :: CostingFunTemplate ModelOneArgument
shapeBData =
  Costing
    "bData"
    (Constant ModelOneArgumentConstantCost 1000)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeBData #-}

shapeUnConstrData :: CostingFunTemplate ModelOneArgument
shapeUnConstrData =
  Costing
    "unConstrData"
    (Constant ModelOneArgumentConstantCost 32696)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeUnConstrData #-}

shapeUnMapData :: CostingFunTemplate ModelOneArgument
shapeUnMapData =
  Costing
    "unMapData"
    (Constant ModelOneArgumentConstantCost 38314)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeUnMapData #-}

shapeUnListData :: CostingFunTemplate ModelOneArgument
shapeUnListData =
  Costing
    "unListData"
    (Constant ModelOneArgumentConstantCost 32247)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeUnListData #-}

shapeUnIData :: CostingFunTemplate ModelOneArgument
shapeUnIData =
  Costing
    "unIData"
    (Constant ModelOneArgumentConstantCost 43357)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeUnIData #-}

shapeUnBData :: CostingFunTemplate ModelOneArgument
shapeUnBData =
  Costing
    "unBData"
    (Constant ModelOneArgumentConstantCost 31220)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeUnBData #-}

shapeEqualsData :: CostingFunTemplate ModelTwoArguments
shapeEqualsData =
  Costing
    "equalsData"
    (Linear ModelTwoArgumentsMinSize 1060367 12586)
    (Constant ModelTwoArgumentsConstantCost 1)
{-# INLINE shapeEqualsData #-}

shapeMkPairData :: CostingFunTemplate ModelTwoArguments
shapeMkPairData =
  Costing
    "mkPairData"
    (Constant ModelTwoArgumentsConstantCost 76511)
    (Constant ModelTwoArgumentsConstantCost 32)
{-# INLINE shapeMkPairData #-}

shapeMkNilData :: CostingFunTemplate ModelOneArgument
shapeMkNilData =
  Costing
    "mkNilData"
    (Constant ModelOneArgumentConstantCost 22558)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeMkNilData #-}

shapeMkNilPairData :: CostingFunTemplate ModelOneArgument
shapeMkNilPairData =
  Costing
    "mkNilPairData"
    (Constant ModelOneArgumentConstantCost 16563)
    (Constant ModelOneArgumentConstantCost 32)
{-# INLINE shapeMkNilPairData #-}

shapeSerialiseData :: CostingFunTemplate ModelOneArgument
shapeSerialiseData =
  Costing
    "serialiseData"
    (Linear ModelOneArgumentLinearInX 1159724 392670)
    (Linear ModelOneArgumentLinearInX 0 2)
{-# INLINE shapeSerialiseData #-}

shapeBls12_381_G1_add :: CostingFunTemplate ModelTwoArguments
shapeBls12_381_G1_add =
  Costing
    "bls12_381_G1_add"
    (Constant ModelTwoArgumentsConstantCost 962335)
    (Constant ModelTwoArgumentsConstantCost 18)
{-# INLINE shapeBls12_381_G1_add #-}

shapeBls12_381_G1_neg :: CostingFunTemplate ModelOneArgument
shapeBls12_381_G1_neg =
  Costing
    "bls12_381_G1_neg"
    (Constant ModelOneArgumentConstantCost 267929)
    (Constant ModelOneArgumentConstantCost 18)
{-# INLINE shapeBls12_381_G1_neg #-}

shapeBls12_381_G1_scalarMul :: CostingFunTemplate ModelTwoArguments
shapeBls12_381_G1_scalarMul =
  Costing
    "bls12_381_G1_scalarMul"
    (Linear ModelTwoArgumentsLinearInX 76433006 8868)
    (Constant ModelTwoArgumentsConstantCost 18)
{-# INLINE shapeBls12_381_G1_scalarMul #-}

shapeBls12_381_G1_multiScalarMul :: CostingFunTemplate ModelTwoArguments
shapeBls12_381_G1_multiScalarMul =
  Costing
    "bls12_381_G1_multiScalarMul"
    (Linear ModelTwoArgumentsLinearInX 321837444 25087669)
    (Constant ModelTwoArgumentsConstantCost 18)
{-# INLINE shapeBls12_381_G1_multiScalarMul #-}

shapeBls12_381_G1_equal :: CostingFunTemplate ModelTwoArguments
shapeBls12_381_G1_equal =
  Costing
    "bls12_381_G1_equal"
    (Constant ModelTwoArgumentsConstantCost 442008)
    (Constant ModelTwoArgumentsConstantCost 1)
{-# INLINE shapeBls12_381_G1_equal #-}

shapeBls12_381_G1_compress :: CostingFunTemplate ModelOneArgument
shapeBls12_381_G1_compress =
  Costing
    "bls12_381_G1_compress"
    (Constant ModelOneArgumentConstantCost 2780678)
    (Constant ModelOneArgumentConstantCost 6)
{-# INLINE shapeBls12_381_G1_compress #-}

shapeBls12_381_G1_uncompress :: CostingFunTemplate ModelOneArgument
shapeBls12_381_G1_uncompress =
  Costing
    "bls12_381_G1_uncompress"
    (Constant ModelOneArgumentConstantCost 52948122)
    (Constant ModelOneArgumentConstantCost 18)
{-# INLINE shapeBls12_381_G1_uncompress #-}

shapeBls12_381_G1_hashToGroup :: CostingFunTemplate ModelTwoArguments
shapeBls12_381_G1_hashToGroup =
  Costing
    "bls12_381_G1_hashToGroup"
    (Linear ModelTwoArgumentsLinearInX 52538055 3756)
    (Constant ModelTwoArgumentsConstantCost 18)
{-# INLINE shapeBls12_381_G1_hashToGroup #-}

shapeBls12_381_G2_add :: CostingFunTemplate ModelTwoArguments
shapeBls12_381_G2_add =
  Costing
    "bls12_381_G2_add"
    (Constant ModelTwoArgumentsConstantCost 1995836)
    (Constant ModelTwoArgumentsConstantCost 36)
{-# INLINE shapeBls12_381_G2_add #-}

shapeBls12_381_G2_neg :: CostingFunTemplate ModelOneArgument
shapeBls12_381_G2_neg =
  Costing
    "bls12_381_G2_neg"
    (Constant ModelOneArgumentConstantCost 284546)
    (Constant ModelOneArgumentConstantCost 36)
{-# INLINE shapeBls12_381_G2_neg #-}

shapeBls12_381_G2_scalarMul :: CostingFunTemplate ModelTwoArguments
shapeBls12_381_G2_scalarMul =
  Costing
    "bls12_381_G2_scalarMul"
    (Linear ModelTwoArgumentsLinearInX 158221314 26549)
    (Constant ModelTwoArgumentsConstantCost 36)
{-# INLINE shapeBls12_381_G2_scalarMul #-}

shapeBls12_381_G2_equal :: CostingFunTemplate ModelTwoArguments
shapeBls12_381_G2_equal =
  Costing
    "bls12_381_G2_equal"
    (Constant ModelTwoArgumentsConstantCost 901022)
    (Constant ModelTwoArgumentsConstantCost 1)
{-# INLINE shapeBls12_381_G2_equal #-}

shapeBls12_381_G2_multiScalarMul :: CostingFunTemplate ModelTwoArguments
shapeBls12_381_G2_multiScalarMul =
  Costing
    "bls12_381_G2_multiScalarMul"
    (Linear ModelTwoArgumentsLinearInX 617887431 67302824)
    (Constant ModelTwoArgumentsConstantCost 36)
{-# INLINE shapeBls12_381_G2_multiScalarMul #-}

shapeBls12_381_G2_compress :: CostingFunTemplate ModelOneArgument
shapeBls12_381_G2_compress =
  Costing
    "bls12_381_G2_compress"
    (Constant ModelOneArgumentConstantCost 3227919)
    (Constant ModelOneArgumentConstantCost 12)
{-# INLINE shapeBls12_381_G2_compress #-}

shapeBls12_381_G2_uncompress :: CostingFunTemplate ModelOneArgument
shapeBls12_381_G2_uncompress =
  Costing
    "bls12_381_G2_uncompress"
    (Constant ModelOneArgumentConstantCost 74698472)
    (Constant ModelOneArgumentConstantCost 36)
{-# INLINE shapeBls12_381_G2_uncompress #-}

shapeBls12_381_G2_hashToGroup :: CostingFunTemplate ModelTwoArguments
shapeBls12_381_G2_hashToGroup =
  Costing
    "bls12_381_G2_hashToGroup"
    (Linear ModelTwoArgumentsLinearInX 166917843 4307)
    (Constant ModelTwoArgumentsConstantCost 36)
{-# INLINE shapeBls12_381_G2_hashToGroup #-}

shapeBls12_381_millerLoop :: CostingFunTemplate ModelTwoArguments
shapeBls12_381_millerLoop =
  Costing
    "bls12_381_millerLoop"
    (Constant ModelTwoArgumentsConstantCost 254006273)
    (Constant ModelTwoArgumentsConstantCost 72)
{-# INLINE shapeBls12_381_millerLoop #-}

shapeBls12_381_mulMlResult :: CostingFunTemplate ModelTwoArguments
shapeBls12_381_mulMlResult =
  Costing
    "bls12_381_mulMlResult"
    (Constant ModelTwoArgumentsConstantCost 2174038)
    (Constant ModelTwoArgumentsConstantCost 72)
{-# INLINE shapeBls12_381_mulMlResult #-}

shapeBls12_381_finalVerify :: CostingFunTemplate ModelTwoArguments
shapeBls12_381_finalVerify =
  Costing
    "bls12_381_finalVerify"
    (Constant ModelTwoArgumentsConstantCost 333849714)
    (Constant ModelTwoArgumentsConstantCost 1)
{-# INLINE shapeBls12_381_finalVerify #-}

shapeKeccak_256 :: CostingFunTemplate ModelOneArgument
shapeKeccak_256 =
  Costing
    "keccak_256"
    (Linear ModelOneArgumentLinearInX 2261318 64571)
    (Constant ModelOneArgumentConstantCost 4)
{-# INLINE shapeKeccak_256 #-}

shapeBlake2b_224 :: CostingFunTemplate ModelOneArgument
shapeBlake2b_224 =
  Costing
    "blake2b_224"
    (Linear ModelOneArgumentLinearInX 207616 8310)
    (Constant ModelOneArgumentConstantCost 4)
{-# INLINE shapeBlake2b_224 #-}

shapeIntegerToByteString :: CostingFunTemplate ModelThreeArguments
shapeIntegerToByteString =
  Costing
    "integerToByteString"
    (Quadratic ModelThreeArgumentsQuadraticInZ 1293828 28716 63)
    (Linear ModelThreeArgumentsLiteralInYOrLinearInZ 0 1)
{-# INLINE shapeIntegerToByteString #-}

shapeByteStringToInteger :: CostingFunTemplate ModelTwoArguments
shapeByteStringToInteger =
  Costing
    "byteStringToInteger"
    (Quadratic ModelTwoArgumentsQuadraticInY 1006041 43623 251)
    (Linear ModelTwoArgumentsLinearInY 0 1)
{-# INLINE shapeByteStringToInteger #-}

shapeAndByteString :: CostingFunTemplate ModelThreeArguments
shapeAndByteString =
  Costing
    "andByteString"
    (Linear2 ModelThreeArgumentsLinearInYAndZ 100181 726 719)
    (Linear ModelThreeArgumentsLinearInMaxYZ 0 1)
{-# INLINE shapeAndByteString #-}

shapeOrByteString :: CostingFunTemplate ModelThreeArguments
shapeOrByteString =
  Costing
    "orByteString"
    (Linear2 ModelThreeArgumentsLinearInYAndZ 100181 726 719)
    (Linear ModelThreeArgumentsLinearInMaxYZ 0 1)
{-# INLINE shapeOrByteString #-}

shapeXorByteString :: CostingFunTemplate ModelThreeArguments
shapeXorByteString =
  Costing
    "xorByteString"
    (Linear2 ModelThreeArgumentsLinearInYAndZ 100181 726 719)
    (Linear ModelThreeArgumentsLinearInMaxYZ 0 1)
{-# INLINE shapeXorByteString #-}

shapeComplementByteString :: CostingFunTemplate ModelOneArgument
shapeComplementByteString =
  Costing
    "complementByteString"
    (Linear ModelOneArgumentLinearInX 107878 680)
    (Linear ModelOneArgumentLinearInX 0 1)
{-# INLINE shapeComplementByteString #-}

shapeReadBit :: CostingFunTemplate ModelTwoArguments
shapeReadBit =
  Costing
    "readBit"
    (Constant ModelTwoArgumentsConstantCost 95336)
    (Constant ModelTwoArgumentsConstantCost 1)
{-# INLINE shapeReadBit #-}

shapeWriteBits :: CostingFunTemplate ModelThreeArguments
shapeWriteBits =
  Costing
    "writeBits"
    (Linear ModelThreeArgumentsLinearInY 281145 18848)
    (Linear ModelThreeArgumentsLinearInX 0 1)
{-# INLINE shapeWriteBits #-}

shapeReplicateByte :: CostingFunTemplate ModelTwoArguments
shapeReplicateByte =
  Costing
    "replicateByte"
    (Linear ModelTwoArgumentsLinearInX 180194 159)
    (Linear ModelTwoArgumentsLinearInX 1 1)
{-# INLINE shapeReplicateByte #-}

shapeShiftByteString :: CostingFunTemplate ModelTwoArguments
shapeShiftByteString =
  Costing
    "shiftByteString"
    (Linear ModelTwoArgumentsLinearInX 158519 8942)
    (Linear ModelTwoArgumentsLinearInX 0 1)
{-# INLINE shapeShiftByteString #-}

shapeRotateByteString :: CostingFunTemplate ModelTwoArguments
shapeRotateByteString =
  Costing
    "rotateByteString"
    (Linear ModelTwoArgumentsLinearInX 159378 8813)
    (Linear ModelTwoArgumentsLinearInX 0 1)
{-# INLINE shapeRotateByteString #-}

shapeCountSetBits :: CostingFunTemplate ModelOneArgument
shapeCountSetBits =
  Costing
    "countSetBits"
    (Linear ModelOneArgumentLinearInX 107490 3298)
    (Constant ModelOneArgumentConstantCost 1)
{-# INLINE shapeCountSetBits #-}

shapeFindFirstSetBit :: CostingFunTemplate ModelOneArgument
shapeFindFirstSetBit =
  Costing
    "findFirstSetBit"
    (Linear ModelOneArgumentLinearInX 106057 655)
    (Constant ModelOneArgumentConstantCost 1)
{-# INLINE shapeFindFirstSetBit #-}

shapeRipemd_160 :: CostingFunTemplate ModelOneArgument
shapeRipemd_160 =
  Costing
    "ripemd_160"
    (Linear ModelOneArgumentLinearInX 1964219 24520)
    (Constant ModelOneArgumentConstantCost 3)
{-# INLINE shapeRipemd_160 #-}

shapeExpModInteger :: CostingFunTemplate ModelThreeArguments
shapeExpModInteger =
  Costing
    "expModInteger"
    (ExpMod ModelThreeArgumentsExpModCost 607153 231697 53144)
    (Linear ModelThreeArgumentsLinearInZ 0 1)
{-# INLINE shapeExpModInteger #-}

shapeDropList :: CostingFunTemplate ModelTwoArguments
shapeDropList =
  Costing
    "dropList"
    (Linear ModelTwoArgumentsLinearInX 116711 1957)
    (Constant ModelTwoArgumentsConstantCost 4)
{-# INLINE shapeDropList #-}

shapeLengthOfArray :: CostingFunTemplate ModelOneArgument
shapeLengthOfArray =
  Costing
    "lengthOfArray"
    (Constant ModelOneArgumentConstantCost 231883)
    (Constant ModelOneArgumentConstantCost 10)
{-# INLINE shapeLengthOfArray #-}

shapeListToArray :: CostingFunTemplate ModelOneArgument
shapeListToArray =
  Costing
    "listToArray"
    (Linear ModelOneArgumentLinearInX 1000 24838)
    (Linear ModelOneArgumentLinearInX 7 1)
{-# INLINE shapeListToArray #-}

shapeIndexArray :: CostingFunTemplate ModelTwoArguments
shapeIndexArray =
  Costing
    "indexArray"
    (Constant ModelTwoArgumentsConstantCost 232010)
    (Constant ModelTwoArgumentsConstantCost 32)
{-# INLINE shapeIndexArray #-}

shapeLookupCoin :: CostingFunTemplate ModelThreeArguments
shapeLookupCoin =
  Costing
    "lookupCoin"
    (Linear ModelThreeArgumentsLinearInZ 219951 9444)
    (Constant ModelThreeArgumentsConstantCost 1)
{-# INLINE shapeLookupCoin #-}

shapeValueContains :: CostingFunTemplate ModelTwoArguments
shapeValueContains =
  Costing
    "valueContains"
    ( diagonal
        ModelTwoArgumentsConstAboveDiagonal
        213283
        (Linear2 ModelTwoArgumentsLinearInXAndY 618401 1998 28258)
    )
    (Constant ModelTwoArgumentsConstantCost 1)
{-# INLINE shapeValueContains #-}

shapeValueData :: CostingFunTemplate ModelOneArgument
shapeValueData =
  Costing
    "valueData"
    (Linear ModelOneArgumentLinearInX 1000 38159)
    (Linear ModelOneArgumentLinearInX 2 22)
{-# INLINE shapeValueData #-}

shapeUnValueData :: CostingFunTemplate ModelOneArgument
shapeUnValueData =
  Costing
    "unValueData"
    (Quadratic ModelOneArgumentQuadraticInX 1000 128595 1)
    (Linear ModelOneArgumentLinearInX 14 18)
{-# INLINE shapeUnValueData #-}

shapeInsertCoin :: CostingFunTemplate ModelFourArguments
shapeInsertCoin =
  Costing
    "insertCoin"
    (Linear ModelFourArgumentsLinearInU 390841 30257)
    (Linear ModelFourArgumentsLinearInU 47 27)
{-# INLINE shapeInsertCoin #-}

shapeUnionValue :: CostingFunTemplate ModelTwoArguments
shapeUnionValue =
  Costing
    "unionValue"
    (Interaction ModelTwoArgumentsWithInteractionInXAndY 1000 228052 228052 3)
    (Linear ModelTwoArgumentsAddedSizes 26 29)
{-# INLINE shapeUnionValue #-}

shapeScaleValue :: CostingFunTemplate ModelTwoArguments
shapeScaleValue =
  Costing
    "scaleValue"
    (Linear ModelTwoArgumentsLinearInY 1000 383231)
    (Linear ModelTwoArgumentsLinearInY 14 29)
{-# INLINE shapeScaleValue #-}

shapeMultiIndexArray :: CostingFunTemplate ModelTwoArguments
shapeMultiIndexArray =
  Costing
    "multiIndexArray"
    (Quadratic ModelTwoArgumentsQuadraticInY 326163 12304 2)
    (Linear ModelTwoArgumentsLinearInY 4 3)
{-# INLINE shapeMultiIndexArray #-}

shapeAssetCount :: CostingFunTemplate ModelOneArgument
shapeAssetCount =
  Costing
    "assetCount"
    (Constant ModelOneArgumentConstantCost 129043)
    (Constant ModelOneArgumentConstantCost 10)
{-# INLINE shapeAssetCount #-}

shapePolicies :: CostingFunTemplate ModelOneArgument
shapePolicies =
  Costing
    "policies"
    (Linear ModelOneArgumentLinearInX 930912 13220)
    (Linear ModelOneArgumentLinearInX 4 3)
{-# INLINE shapePolicies #-}

shapeKeepPolicies :: CostingFunTemplate ModelTwoArguments
shapeKeepPolicies =
  Costing
    "keepPolicies"
    (Linear ModelTwoArgumentsMultipliedSizes 335279 57077)
    (Linear ModelTwoArgumentsMultipliedSizes 32 32)
{-# INLINE shapeKeepPolicies #-}

shapeDropPolicies :: CostingFunTemplate ModelTwoArguments
shapeDropPolicies =
  Costing
    "dropPolicies"
    (Linear ModelTwoArgumentsMultipliedSizes 345402 57932)
    (Linear ModelTwoArgumentsMultipliedSizes 32 36)
{-# INLINE shapeDropPolicies #-}
