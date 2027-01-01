{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Cost.Size where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Int
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Builtin
import qualified MAlonzo.Code.Builtin.ByteString.Base
import qualified MAlonzo.Code.Builtin.Constant.AtomicType
import qualified MAlonzo.Code.Builtin.Signature
import qualified MAlonzo.Code.Cost.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.RawU
import qualified MAlonzo.Code.Untyped.CEK
import qualified MAlonzo.Code.Utils

import PlutusCore.Evaluation.Machine.ExMemoryUsage
import PlutusCore.Evaluation.Machine.CostStream
import Data.SatInt
import FFI.ByteString (toHS)
import FFI.Constant (dataToHS)
size = fromSatInt . sumCostStream . flattenCostRose . memoryUsage
-- Cost.Size.integerSize
d_integerSize_4 :: Integer -> Integer
d_integerSize_4 = size
-- Cost.Size.byteStringSize
d_byteStringSize_6 ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 -> Integer
d_byteStringSize_6 = size . toHS
-- Cost.Size.g1ElementSize
d_g1ElementSize_8 ::
  MAlonzo.Code.Utils.T_Bls12'45'381'45'G1'45'Element_680 -> Integer
d_g1ElementSize_8 = size
-- Cost.Size.g2ElementSize
d_g2ElementSize_10 ::
  MAlonzo.Code.Utils.T_Bls12'45'381'45'G2'45'Element_684 -> Integer
d_g2ElementSize_10 = size
-- Cost.Size.mlResultElementSize
d_mlResultElementSize_12 ::
  MAlonzo.Code.Utils.T_Bls12'45'381'45'MlResult_688 -> Integer
d_mlResultElementSize_12 = size
-- Cost.Size.dataSize
d_dataSize_14 :: MAlonzo.Code.Utils.T_DATA_608 -> Integer
d_dataSize_14 = size . dataToHS
-- Cost.Size.dataNodeCount
d_dataNodeCount_16 :: MAlonzo.Code.Utils.T_DATA_608 -> Integer
d_dataNodeCount_16 = size . DataNodeCount . dataToHS
-- Cost.Size.boolSize
d_boolSize_18 :: Bool -> Integer
d_boolSize_18 = size
-- Cost.Size.unitSize
d_unitSize_20 ::
  MAlonzo.Code.Agda.Builtin.Unit.T_'8868'_6 -> Integer
d_unitSize_20 = size
-- Cost.Size.stringSize
d_stringSize_22 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 -> Integer
d_stringSize_22 = size
-- Cost.Size.valueSize
d_valueSize_24 :: MAlonzo.Code.Utils.T_Value_692 -> Integer
d_valueSize_24 = size
-- Cost.Size.valueMaxDepth
d_valueMaxDepth_26 :: MAlonzo.Code.Utils.T_Value_692 -> Integer
d_valueMaxDepth_26 = size . ValueMaxDepth
-- Cost.Size.valueOuterSize
d_valueOuterSize_28 :: MAlonzo.Code.Utils.T_Value_692 -> Integer
d_valueOuterSize_28 = size . ValueOuterSize
-- Cost.Size.valueOuterDepth
d_valueOuterDepth_30 :: MAlonzo.Code.Utils.T_Value_692 -> Integer
d_valueOuterDepth_30 = size . ValueOuterDepth
-- Cost.Size.defaultConstantMeasure
d_defaultConstantMeasure_32 ::
  MAlonzo.Code.RawU.T_TmCon_204 -> Integer
d_defaultConstantMeasure_32 v0
  = case coe v0 of
      MAlonzo.Code.RawU.C_tmCon_208 v1 v2
        -> case coe v1 of
             MAlonzo.Code.Builtin.Signature.C_atomic_12 v4
               -> case coe v4 of
                    MAlonzo.Code.Builtin.Constant.AtomicType.C_aInteger_8
                      -> coe d_integerSize_4 v2
                    MAlonzo.Code.Builtin.Constant.AtomicType.C_aBytestring_10
                      -> coe d_byteStringSize_6 v2
                    MAlonzo.Code.Builtin.Constant.AtomicType.C_aString_12
                      -> coe d_stringSize_22 v2
                    MAlonzo.Code.Builtin.Constant.AtomicType.C_aUnit_14
                      -> coe d_unitSize_20 v2
                    MAlonzo.Code.Builtin.Constant.AtomicType.C_aBool_16
                      -> coe d_boolSize_18 v2
                    MAlonzo.Code.Builtin.Constant.AtomicType.C_aData_18
                      -> coe d_dataSize_14 v2
                    MAlonzo.Code.Builtin.Constant.AtomicType.C_aValue_20
                      -> coe d_valueSize_24 v2
                    MAlonzo.Code.Builtin.Constant.AtomicType.C_aBls12'45'381'45'g1'45'element_22
                      -> coe d_g1ElementSize_8 v2
                    MAlonzo.Code.Builtin.Constant.AtomicType.C_aBls12'45'381'45'g2'45'element_24
                      -> coe d_g2ElementSize_10 v2
                    MAlonzo.Code.Builtin.Constant.AtomicType.C_aBls12'45'381'45'mlresult_26
                      -> coe d_mlResultElementSize_12 v2
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Builtin.Signature.C_list_16 v4
               -> coe MAlonzo.Code.Utils.du_length_490 (coe v2)
             MAlonzo.Code.Builtin.Signature.C_array_20 v4
               -> let v5
                        = coe MAlonzo.Code.Builtin.d_HSlengthOfArray_420 erased v2 in
                  coe
                    (case coe v5 of
                       0 -> coe (1 :: Integer)
                       _ | coe geqInt (coe v5) (coe (1 :: Integer)) -> coe v5
                       _ -> coe (1 :: Integer))
             MAlonzo.Code.Builtin.Signature.C_pair_24 v4 v5
               -> coe seq (coe v2) (coe (1 :: Integer))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Cost.Size.defaultValueMeasure
d_defaultValueMeasure_90 ::
  MAlonzo.Code.Untyped.CEK.T_Value_14 -> Integer
d_defaultValueMeasure_90 v0
  = let v1 = 0 :: Integer in
    coe
      (case coe v0 of
         MAlonzo.Code.Untyped.CEK.C_V'45'con_50 v2 v3
           -> coe
                d_defaultConstantMeasure_32
                (coe MAlonzo.Code.RawU.C_tmCon_208 (coe v2) (coe v3))
         _ -> coe v1)
-- Cost.Size.valueMaxDepthMeasure
d_valueMaxDepthMeasure_96 ::
  MAlonzo.Code.Untyped.CEK.T_Value_14 -> Integer
d_valueMaxDepthMeasure_96 v0
  = let v1 = 0 :: Integer in
    coe
      (case coe v0 of
         MAlonzo.Code.Untyped.CEK.C_V'45'con_50 v2 v3
           -> case coe v2 of
                MAlonzo.Code.Builtin.Signature.C_atomic_12 v5
                  -> case coe v5 of
                       MAlonzo.Code.Builtin.Constant.AtomicType.C_aValue_20
                         -> coe d_valueMaxDepth_26 v3
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Cost.Size.valueOuterSizeMeasure
d_valueOuterSizeMeasure_100 ::
  MAlonzo.Code.Untyped.CEK.T_Value_14 -> Integer
d_valueOuterSizeMeasure_100 v0
  = let v1 = 0 :: Integer in
    coe
      (case coe v0 of
         MAlonzo.Code.Untyped.CEK.C_V'45'con_50 v2 v3
           -> case coe v2 of
                MAlonzo.Code.Builtin.Signature.C_atomic_12 v5
                  -> case coe v5 of
                       MAlonzo.Code.Builtin.Constant.AtomicType.C_aValue_20
                         -> coe d_valueOuterSize_28 v3
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Cost.Size.valueOuterDepthMeasure
d_valueOuterDepthMeasure_104 ::
  MAlonzo.Code.Untyped.CEK.T_Value_14 -> Integer
d_valueOuterDepthMeasure_104 v0
  = let v1 = 0 :: Integer in
    coe
      (case coe v0 of
         MAlonzo.Code.Untyped.CEK.C_V'45'con_50 v2 v3
           -> case coe v2 of
                MAlonzo.Code.Builtin.Signature.C_atomic_12 v5
                  -> case coe v5 of
                       MAlonzo.Code.Builtin.Constant.AtomicType.C_aValue_20
                         -> coe d_valueOuterDepth_30 v3
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Cost.Size.dataNodeCountMeasure
d_dataNodeCountMeasure_108 ::
  MAlonzo.Code.Untyped.CEK.T_Value_14 -> Integer
d_dataNodeCountMeasure_108 v0
  = let v1 = 0 :: Integer in
    coe
      (case coe v0 of
         MAlonzo.Code.Untyped.CEK.C_V'45'con_50 v2 v3
           -> case coe v2 of
                MAlonzo.Code.Builtin.Signature.C_atomic_12 v5
                  -> case coe v5 of
                       MAlonzo.Code.Builtin.Constant.AtomicType.C_aData_18
                         -> coe d_dataNodeCount_16 v3
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Cost.Size.numBytesAsWords
d_numBytesAsWords_112 ::
  MAlonzo.Code.Untyped.CEK.T_Value_14 -> Integer
d_numBytesAsWords_112 v0
  = let v1 = 0 :: Integer in
    coe
      (case coe v0 of
         MAlonzo.Code.Untyped.CEK.C_V'45'con_50 v2 v3
           -> case coe v2 of
                MAlonzo.Code.Builtin.Signature.C_atomic_12 v5
                  -> case coe v5 of
                       MAlonzo.Code.Builtin.Constant.AtomicType.C_aInteger_8
                         -> case coe v3 of
                              _ | coe geqInt (coe v3) (coe (1 :: Integer)) ->
                                  let v6 = subInt (coe v3) (coe (1 :: Integer)) in
                                  coe
                                    (coe
                                       addInt (coe (1 :: Integer))
                                       (coe
                                          MAlonzo.Code.Data.Nat.Base.du__'47'__318 (coe v6)
                                          (coe (8 :: Integer))))
                              0 -> coe v1
                              _ -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
