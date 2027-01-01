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

module MAlonzo.Code.Builtin.ByteString where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Builtin.Binary
import qualified MAlonzo.Code.Builtin.ByteString.Base
import qualified MAlonzo.Code.Builtin.ByteString.Order
import qualified MAlonzo.Code.Builtin.CByteString
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Data.Vec.Base
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core
import qualified MAlonzo.Code.Relation.Nullary.Reflects
import qualified MAlonzo.Code.Utils

-- Builtin.ByteString.fitsInt64
d_fitsInt64_4 :: Integer -> Bool
d_fitsInt64_4 v0
  = case coe v0 of
      _ | coe geqInt (coe v0) (coe (0 :: Integer)) ->
          coe
            ltInt (coe v0)
            (coe
               MAlonzo.Code.Data.Nat.Base.d__'94'__276 (coe (2 :: Integer))
               (coe (63 :: Integer)))
      _ -> let v1 = subInt (coe (-1 :: Integer)) (coe v0) in
           coe
             (coe
                ltInt (coe v1)
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'94'__276 (coe (2 :: Integer))
                   (coe (63 :: Integer))))
-- Builtin.ByteString.appendByteString
agdaAppendByteString ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Agda.Builtin.Maybe.T_Maybe_10
    () MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6
agdaAppendByteString = coe d_appendByteString_10
d_appendByteString_10 ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  Maybe MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6
d_appendByteString_10 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe MAlonzo.Code.Builtin.CByteString.d_mkCByteString_16 (coe v0))
      (coe
         (\ v2 ->
            case coe v2 of
              MAlonzo.Code.Builtin.CByteString.C_cBS_10 v3
                -> coe
                     MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                     (coe MAlonzo.Code.Builtin.CByteString.d_mkCByteString_16 (coe v1))
                     (coe
                        (\ v5 ->
                           case coe v5 of
                             MAlonzo.Code.Builtin.CByteString.C_cBS_10 v6
                               -> coe
                                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                    (coe
                                       MAlonzo.Code.Builtin.ByteString.Base.d__'43''43'__116
                                       (coe v3) (coe v6))
                             _ -> MAlonzo.RTE.mazUnreachableError))
              _ -> MAlonzo.RTE.mazUnreachableError))
-- Builtin.ByteString.consByteStringV2
agdaConsByteStringV2 ::
  Integer ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Agda.Builtin.Maybe.T_Maybe_10
    () MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6
agdaConsByteStringV2 = coe d_consByteStringV2_24
d_consByteStringV2_24 ::
  Integer ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  Maybe MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6
d_consByteStringV2_24 v0 v1
  = case coe v0 of
      _ | coe geqInt (coe v0) (coe (0 :: Integer)) ->
          let v2
                = coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
                    (\ v2 ->
                       coe
                         MAlonzo.Code.Data.Nat.Properties.du_'8804''7495''8658''8804'_2854
                         (coe addInt (coe (1 :: Integer)) (coe v0)))
                    (coe
                       MAlonzo.Code.Data.Nat.Properties.du_'8804''8658''8804''7495'_2866)
                    (coe
                       MAlonzo.Code.Relation.Nullary.Decidable.Core.d_T'63'_72
                       (coe
                          MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                          (coe addInt (coe (1 :: Integer)) (coe v0))
                          (coe
                             MAlonzo.Code.Data.Nat.Base.d__'94'__276 (coe (2 :: Integer))
                             (coe (8 :: Integer))))) in
          coe
            (case coe v2 of
               MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v3 v4
                 -> if coe v3
                      then coe
                             seq (coe v4)
                             (coe
                                MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                (coe MAlonzo.Code.Builtin.CByteString.d_mkCByteString_16 (coe v1))
                                (coe
                                   (\ v5 ->
                                      case coe v5 of
                                        MAlonzo.Code.Builtin.CByteString.C_cBS_10 v6
                                          -> coe
                                               MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                               (coe
                                                  MAlonzo.Code.Builtin.ByteString.Base.C__'8759'__10
                                                  (coe
                                                     MAlonzo.Code.Builtin.Binary.du_natToByte_120
                                                     (coe v0))
                                                  (coe v6))
                                        _ -> MAlonzo.RTE.mazUnreachableError)))
                      else coe
                             seq (coe v4) (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
               _ -> MAlonzo.RTE.mazUnreachableError)
      _ -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Builtin.ByteString.sliceByteString
agdaSliceByteString ::
  Integer ->
  Integer ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Agda.Builtin.Maybe.T_Maybe_10
    () MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6
agdaSliceByteString = coe d_sliceByteString_48
d_sliceByteString_48 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  Maybe MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6
d_sliceByteString_48 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe MAlonzo.Code.Builtin.CByteString.d_mkCByteString_16 (coe v2))
      (coe
         (\ v3 ->
            case coe v3 of
              MAlonzo.Code.Builtin.CByteString.C_cBS_10 v4
                -> coe
                     MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                     (coe
                        MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                        (coe d_fitsInt64_4 (coe v0)) (coe d_fitsInt64_4 (coe v1)))
                     (coe
                        MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                        (coe
                           MAlonzo.Code.Builtin.ByteString.Base.d_take_130
                           (coe du_clamp_60 (coe v1))
                           (coe
                              MAlonzo.Code.Builtin.ByteString.Base.d_drop_140
                              (coe du_clamp_60 (coe v0)) (coe v4))))
                     (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
              _ -> MAlonzo.RTE.mazUnreachableError))
-- Builtin.ByteString._.clamp
d_clamp_60 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  Integer -> Integer
d_clamp_60 ~v0 ~v1 ~v2 v3 = du_clamp_60 v3
du_clamp_60 :: Integer -> Integer
du_clamp_60 v0
  = case coe v0 of
      _ | coe geqInt (coe v0) (coe (0 :: Integer)) -> coe v0
      _ -> coe (0 :: Integer)
-- Builtin.ByteString.lengthOfByteString
agdaLengthOfByteString ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 -> Integer
agdaLengthOfByteString = coe d_lengthOfByteString_68
d_lengthOfByteString_68 ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 -> Integer
d_lengthOfByteString_68 v0
  = coe MAlonzo.Code.Builtin.ByteString.Base.d_length_126 (coe v0)
-- Builtin.ByteString.indexByteString
agdaIndexByteString ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Maybe.T_Maybe_10 () Integer
agdaIndexByteString = coe d_indexByteString_70
d_indexByteString_70 ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  Integer -> Maybe Integer
d_indexByteString_70 v0 v1
  = case coe v1 of
      _ | coe geqInt (coe v1) (coe (0 :: Integer)) ->
          coe
            MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
            (coe MAlonzo.Code.Builtin.CByteString.d_mkCByteString_16 (coe v0))
            (coe
               (\ v2 ->
                  case coe v2 of
                    MAlonzo.Code.Builtin.CByteString.C_cBS_10 v3
                      -> coe
                           MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                           (coe
                              MAlonzo.Code.Builtin.ByteString.Base.d_index_150 (coe v1) (coe v3))
                           (coe
                              (\ v5 ->
                                 coe
                                   MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                   (coe MAlonzo.Code.Builtin.Binary.d_byteToNat_124 (coe v5))))
                    _ -> MAlonzo.RTE.mazUnreachableError))
      _ -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Builtin.ByteString.equalsByteString
agdaEqualsByteString ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Agda.Builtin.Maybe.T_Maybe_10 () Bool
agdaEqualsByteString = coe d_equalsByteString_82
d_equalsByteString_82 ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 -> Maybe Bool
d_equalsByteString_82 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe MAlonzo.Code.Builtin.CByteString.d_mkCByteString_16 (coe v0))
      (coe
         (\ v2 ->
            case coe v2 of
              MAlonzo.Code.Builtin.CByteString.C_cBS_10 v3
                -> coe
                     MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                     (coe MAlonzo.Code.Builtin.CByteString.d_mkCByteString_16 (coe v1))
                     (coe
                        (\ v5 ->
                           case coe v5 of
                             MAlonzo.Code.Builtin.CByteString.C_cBS_10 v6
                               -> coe
                                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                    (coe
                                       MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
                                       (coe
                                          MAlonzo.Code.Builtin.ByteString.Base.d__'8799'__78
                                          (coe v3) (coe v6)))
                             _ -> MAlonzo.RTE.mazUnreachableError))
              _ -> MAlonzo.RTE.mazUnreachableError))
-- Builtin.ByteString.lessThanByteString
agdaLessThanByteString ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Agda.Builtin.Maybe.T_Maybe_10 () Bool
agdaLessThanByteString = coe d_lessThanByteString_96
d_lessThanByteString_96 ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 -> Maybe Bool
d_lessThanByteString_96 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe MAlonzo.Code.Builtin.CByteString.d_mkCByteString_16 (coe v0))
      (coe
         (\ v2 ->
            case coe v2 of
              MAlonzo.Code.Builtin.CByteString.C_cBS_10 v3
                -> coe
                     MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                     (coe MAlonzo.Code.Builtin.CByteString.d_mkCByteString_16 (coe v1))
                     (coe
                        (\ v5 ->
                           case coe v5 of
                             MAlonzo.Code.Builtin.CByteString.C_cBS_10 v6
                               -> coe
                                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                    (coe
                                       MAlonzo.Code.Builtin.ByteString.Order.d__'60''7495'__332
                                       (coe v3) (coe v6))
                             _ -> MAlonzo.RTE.mazUnreachableError))
              _ -> MAlonzo.RTE.mazUnreachableError))
-- Builtin.ByteString.lessThanEqualsByteString
agdaLessThanEqualsByteString ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Agda.Builtin.Maybe.T_Maybe_10 () Bool
agdaLessThanEqualsByteString = coe d_lessThanEqualsByteString_110
d_lessThanEqualsByteString_110 ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 -> Maybe Bool
d_lessThanEqualsByteString_110 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe MAlonzo.Code.Builtin.CByteString.d_mkCByteString_16 (coe v0))
      (coe
         (\ v2 ->
            case coe v2 of
              MAlonzo.Code.Builtin.CByteString.C_cBS_10 v3
                -> coe
                     MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                     (coe MAlonzo.Code.Builtin.CByteString.d_mkCByteString_16 (coe v1))
                     (coe
                        (\ v5 ->
                           case coe v5 of
                             MAlonzo.Code.Builtin.CByteString.C_cBS_10 v6
                               -> coe
                                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                    (coe
                                       MAlonzo.Code.Builtin.ByteString.Order.d__'8804''7495'__338
                                       (coe v3) (coe v6))
                             _ -> MAlonzo.RTE.mazUnreachableError))
              _ -> MAlonzo.RTE.mazUnreachableError))
-- Builtin.ByteString.integerToByteString
agdaIntegerToByteString ::
  Bool ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Maybe.T_Maybe_10
    () MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6
agdaIntegerToByteString = coe d_integerToByteString_124
d_integerToByteString_124 ::
  Bool ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6
d_integerToByteString_124 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         _ | coe geqInt (coe v1) (coe (0 :: Integer)) ->
             let v4
                   = case coe v2 of
                       _ | coe geqInt (coe v2) (coe (0 :: Integer)) ->
                           let v4
                                 = coe
                                     MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
                                     (\ v4 ->
                                        coe
                                          MAlonzo.Code.Data.Nat.Properties.du_'8804''7495''8658''8804'_2854
                                          (coe v1))
                                     (coe
                                        MAlonzo.Code.Data.Nat.Properties.du_'8804''8658''8804''7495'_2866)
                                     (coe
                                        MAlonzo.Code.Relation.Nullary.Decidable.Core.d_T'63'_72
                                        (coe
                                           MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v1)
                                           (coe (8192 :: Integer)))) in
                           coe
                             (let v5
                                    = coe
                                        MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
                                        (\ v5 ->
                                           coe
                                             MAlonzo.Code.Data.Nat.Properties.du_'8804''7495''8658''8804'_2854
                                             (coe addInt (coe (1 :: Integer)) (coe v2)))
                                        (coe
                                           MAlonzo.Code.Data.Nat.Properties.du_'8804''8658''8804''7495'_2866)
                                        (coe
                                           MAlonzo.Code.Relation.Nullary.Decidable.Core.d_T'63'_72
                                           (coe
                                              MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                                              (coe addInt (coe (1 :: Integer)) (coe v2))
                                              (coe
                                                 MAlonzo.Code.Data.Nat.Base.d__'94'__276
                                                 (coe (2 :: Integer))
                                                 (coe mulInt (coe (8 :: Integer)) (coe v1))))) in
                              coe
                                (case coe v4 of
                                   MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v6 v7
                                     -> case coe v6 of
                                          MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                            -> case coe v7 of
                                                 MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v8
                                                   -> case coe v5 of
                                                        MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v9 v10
                                                          -> case coe v9 of
                                                               MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                                                 -> case coe v10 of
                                                                      MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v11
                                                                        -> coe
                                                                             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                                             (coe
                                                                                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                                                                (coe v0)
                                                                                (coe
                                                                                   MAlonzo.Code.Builtin.ByteString.Base.du_natToByteStringLenBE_254
                                                                                   (coe v1)
                                                                                   (coe v2))
                                                                                (coe
                                                                                   MAlonzo.Code.Builtin.ByteString.Base.du_natToByteStringLenLE_234
                                                                                   (coe v1)
                                                                                   (coe v2)))
                                                                      _ -> coe
                                                                             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                                                               _ -> coe
                                                                      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                                                        _ -> MAlonzo.RTE.mazUnreachableError
                                                 _ -> coe
                                                        MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                                          _ -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                                   _ -> MAlonzo.RTE.mazUnreachableError))
                       _ -> coe v3 in
             coe
               (case coe v1 of
                  0 -> case coe v2 of
                         _ | coe geqInt (coe v2) (coe (0 :: Integer)) ->
                             let v5
                                   = let v5
                                           = coe
                                               MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
                                               (\ v5 ->
                                                  coe
                                                    MAlonzo.Code.Data.Nat.Properties.du_'8804''7495''8658''8804'_2854
                                                    (coe addInt (coe (1 :: Integer)) (coe v2)))
                                               (coe
                                                  MAlonzo.Code.Data.Nat.Properties.du_'8804''8658''8804''7495'_2866)
                                               (coe
                                                  MAlonzo.Code.Relation.Nullary.Decidable.Core.d_T'63'_72
                                                  (coe
                                                     MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                                                     (coe addInt (coe (1 :: Integer)) (coe v2))
                                                     (coe
                                                        MAlonzo.Code.Data.Nat.Base.d__'94'__276
                                                        (coe (2 :: Integer))
                                                        (coe (65536 :: Integer))))) in
                                     coe
                                       (case coe v5 of
                                          MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v6 v7
                                            -> if coe v6
                                                 then coe
                                                        seq (coe v7)
                                                        (coe
                                                           MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                           (coe
                                                              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                                              (coe v0)
                                                              (coe
                                                                 MAlonzo.Code.Builtin.ByteString.Base.du_natToByteStringBE_244
                                                                 (coe v2))
                                                              (coe
                                                                 MAlonzo.Code.Builtin.ByteString.Base.du_natToByteStringLE_226
                                                                 (coe v2))))
                                                 else coe
                                                        seq (coe v7)
                                                        (coe
                                                           MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                                          _ -> MAlonzo.RTE.mazUnreachableError) in
                             coe
                               (case coe v2 of
                                  0 -> coe
                                         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                         (coe MAlonzo.Code.Builtin.ByteString.Base.C_'91''93'_8)
                                  _ -> coe v5)
                         _ -> coe v3
                  _ -> coe v4)
         _ -> coe v3)
-- Builtin.ByteString.byteStringToInteger
agdaByteStringToInteger ::
  Bool ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Agda.Builtin.Maybe.T_Maybe_10 () Integer
agdaByteStringToInteger = coe d_byteStringToInteger_168
d_byteStringToInteger_168 ::
  Bool ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  Maybe Integer
d_byteStringToInteger_168 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe MAlonzo.Code.Builtin.CByteString.d_mkCByteString_16 (coe v1))
      (coe
         (\ v2 ->
            case coe v2 of
              MAlonzo.Code.Builtin.CByteString.C_cBS_10 v3
                -> coe
                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                     (coe
                        MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v0)
                        (coe
                           MAlonzo.Code.Builtin.ByteString.Base.d_byteStringToNatBE_268
                           (coe v3))
                        (coe
                           MAlonzo.Code.Builtin.ByteString.Base.d_byteStringToNatLE_262
                           (coe v3)))
              _ -> MAlonzo.RTE.mazUnreachableError))
-- Builtin.ByteString.andByteString
agdaAndByteString ::
  Bool ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Agda.Builtin.Maybe.T_Maybe_10
    () MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6
agdaAndByteString = coe d_andByteString_178
d_andByteString_178 ::
  Bool ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  Maybe MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6
d_andByteString_178 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe MAlonzo.Code.Builtin.CByteString.d_mkCByteString_16 (coe v1))
      (coe
         (\ v3 ->
            case coe v3 of
              MAlonzo.Code.Builtin.CByteString.C_cBS_10 v4
                -> coe
                     MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                     (coe MAlonzo.Code.Builtin.CByteString.d_mkCByteString_16 (coe v2))
                     (coe
                        (\ v6 ->
                           case coe v6 of
                             MAlonzo.Code.Builtin.CByteString.C_cBS_10 v7
                               -> coe
                                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                    (coe MAlonzo.Code.Builtin.ByteString.Base.d_bitAnd_510 v0 v4 v7)
                             _ -> MAlonzo.RTE.mazUnreachableError))
              _ -> MAlonzo.RTE.mazUnreachableError))
-- Builtin.ByteString.orByteString
agdaOrByteString ::
  Bool ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Agda.Builtin.Maybe.T_Maybe_10
    () MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6
agdaOrByteString = coe d_orByteString_194
d_orByteString_194 ::
  Bool ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  Maybe MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6
d_orByteString_194 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe MAlonzo.Code.Builtin.CByteString.d_mkCByteString_16 (coe v1))
      (coe
         (\ v3 ->
            case coe v3 of
              MAlonzo.Code.Builtin.CByteString.C_cBS_10 v4
                -> coe
                     MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                     (coe MAlonzo.Code.Builtin.CByteString.d_mkCByteString_16 (coe v2))
                     (coe
                        (\ v6 ->
                           case coe v6 of
                             MAlonzo.Code.Builtin.CByteString.C_cBS_10 v7
                               -> coe
                                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                    (coe MAlonzo.Code.Builtin.ByteString.Base.d_bitOr_514 v0 v4 v7)
                             _ -> MAlonzo.RTE.mazUnreachableError))
              _ -> MAlonzo.RTE.mazUnreachableError))
-- Builtin.ByteString.xorByteString
agdaXorByteString ::
  Bool ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Agda.Builtin.Maybe.T_Maybe_10
    () MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6
agdaXorByteString = coe d_xorByteString_210
d_xorByteString_210 ::
  Bool ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  Maybe MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6
d_xorByteString_210 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe MAlonzo.Code.Builtin.CByteString.d_mkCByteString_16 (coe v1))
      (coe
         (\ v3 ->
            case coe v3 of
              MAlonzo.Code.Builtin.CByteString.C_cBS_10 v4
                -> coe
                     MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                     (coe MAlonzo.Code.Builtin.CByteString.d_mkCByteString_16 (coe v2))
                     (coe
                        (\ v6 ->
                           case coe v6 of
                             MAlonzo.Code.Builtin.CByteString.C_cBS_10 v7
                               -> coe
                                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                    (coe MAlonzo.Code.Builtin.ByteString.Base.d_bitXor_518 v0 v4 v7)
                             _ -> MAlonzo.RTE.mazUnreachableError))
              _ -> MAlonzo.RTE.mazUnreachableError))
-- Builtin.ByteString.complementByteString
agdaComplementByteString ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Agda.Builtin.Maybe.T_Maybe_10
    () MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6
agdaComplementByteString = coe d_complementByteString_226
d_complementByteString_226 ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  Maybe MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6
d_complementByteString_226 v0
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe MAlonzo.Code.Builtin.CByteString.d_mkCByteString_16 (coe v0))
      (coe
         (\ v1 ->
            case coe v1 of
              MAlonzo.Code.Builtin.CByteString.C_cBS_10 v2
                -> coe
                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                     (coe MAlonzo.Code.Builtin.ByteString.Base.d_complement_522 v2)
              _ -> MAlonzo.RTE.mazUnreachableError))
-- Builtin.ByteString.shiftByteString
agdaShiftByteString ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Maybe.T_Maybe_10
    () MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6
agdaShiftByteString = coe d_shiftByteString_234
d_shiftByteString_234 ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  Integer ->
  Maybe MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6
d_shiftByteString_234 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe d_fitsInt64_4 (coe v1))
      (coe
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
         (coe
            MAlonzo.Code.Builtin.ByteString.Base.d_shift_524 (coe v0)
            (coe v1)))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
-- Builtin.ByteString.rotateByteString
agdaRotateByteString ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Maybe.T_Maybe_10
    () MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6
agdaRotateByteString = coe d_rotateByteString_240
d_rotateByteString_240 ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  Integer ->
  Maybe MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6
d_rotateByteString_240 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe d_fitsInt64_4 (coe v1))
      (coe
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
         (coe
            MAlonzo.Code.Builtin.ByteString.Base.d_rotate_534 (coe v0)
            (coe v1)))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
-- Builtin.ByteString.countSetBits
agdaCountSetBits ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Agda.Builtin.Maybe.T_Maybe_10 () Integer
agdaCountSetBits = coe d_countSetBits_246
d_countSetBits_246 ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  Maybe Integer
d_countSetBits_246 v0
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe MAlonzo.Code.Builtin.CByteString.d_mkCByteString_16 (coe v0))
      (coe
         (\ v1 ->
            case coe v1 of
              MAlonzo.Code.Builtin.CByteString.C_cBS_10 v2
                -> coe
                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                     (coe MAlonzo.Code.Builtin.ByteString.Base.d_countBits_544 (coe v2))
              _ -> MAlonzo.RTE.mazUnreachableError))
-- Builtin.ByteString.findFirstSetBit
agdaFindFirstSetBit ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Agda.Builtin.Maybe.T_Maybe_10 () Integer
agdaFindFirstSetBit = coe d_findFirstSetBit_254
d_findFirstSetBit_254 ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  Maybe Integer
d_findFirstSetBit_254 v0
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe MAlonzo.Code.Builtin.CByteString.d_mkCByteString_16 (coe v0))
      (coe
         (\ v1 ->
            case coe v1 of
              MAlonzo.Code.Builtin.CByteString.C_cBS_10 v2
                -> coe
                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                     (coe
                        MAlonzo.Code.Builtin.ByteString.Base.d_findFirstBit_548 (coe v2))
              _ -> MAlonzo.RTE.mazUnreachableError))
-- Builtin.ByteString.readBit
agdaReadBit ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Maybe.T_Maybe_10 () Bool
agdaReadBit = coe d_readBit_262
d_readBit_262 ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  Integer -> Maybe Bool
d_readBit_262 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe MAlonzo.Code.Builtin.CByteString.d_mkCByteString_16 (coe v0))
      (coe
         (\ v2 ->
            case coe v2 of
              MAlonzo.Code.Builtin.CByteString.C_cBS_10 v3
                -> coe
                     MAlonzo.Code.Data.Maybe.Base.du_map_64
                     (coe
                        MAlonzo.Code.Data.Vec.Base.du_lookup_82
                        (coe MAlonzo.Code.Builtin.ByteString.Base.d_toBits_322 (coe v3)))
                     (MAlonzo.Code.Utils.d_intToFin_140
                        (coe
                           mulInt
                           (coe MAlonzo.Code.Builtin.ByteString.Base.d_length_126 (coe v3))
                           (coe (8 :: Integer)))
                        (coe v1))
              _ -> MAlonzo.RTE.mazUnreachableError))
-- Builtin.ByteString.writeBits
agdaWriteBits ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Utils.T_List_454 Integer ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Maybe.T_Maybe_10
    () MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6
agdaWriteBits = coe d_writeBits_272
d_writeBits_272 ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Utils.T_List_454 Integer ->
  Bool -> Maybe MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6
d_writeBits_272 v0 v1 v2
  = let v3
          = coe
              MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
              (\ v3 ->
                 coe
                   MAlonzo.Code.Data.Nat.Properties.du_'8804''7495''8658''8804'_2854
                   (coe MAlonzo.Code.Builtin.ByteString.Base.d_length_126 (coe v0)))
              (coe
                 MAlonzo.Code.Data.Nat.Properties.du_'8804''8658''8804''7495'_2866)
              (coe
                 MAlonzo.Code.Relation.Nullary.Decidable.Core.d_T'63'_72
                 (coe
                    MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                    (coe MAlonzo.Code.Builtin.ByteString.Base.d_length_126 (coe v0))
                    (coe (4096 :: Integer)))) in
    coe
      (case coe v3 of
         MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v4 v5
           -> if coe v4
                then coe
                       seq (coe v5)
                       (coe
                          MAlonzo.Code.Data.Maybe.Base.du_map_64
                          (\ v6 ->
                             MAlonzo.Code.Builtin.ByteString.Base.d_fromBits_352
                               (coe MAlonzo.Code.Builtin.ByteString.Base.d_length_126 (coe v0))
                               (coe
                                  MAlonzo.Code.Builtin.ByteString.Base.du_setBits_448
                                  (coe MAlonzo.Code.Utils.du_toList_512 (coe v6)) (coe v2)
                                  (coe MAlonzo.Code.Builtin.ByteString.Base.d_toBits_322 (coe v0))))
                          (coe
                             MAlonzo.Code.Utils.du_mapM_598
                             (coe MAlonzo.Code.Utils.d_MaybeMonad_316)
                             (coe
                                MAlonzo.Code.Utils.d_intToFin_140
                                (coe
                                   mulInt
                                   (coe MAlonzo.Code.Builtin.ByteString.Base.d_length_126 (coe v0))
                                   (coe (8 :: Integer))))
                             (coe v1)))
                else coe
                       seq (coe v5) (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
         _ -> MAlonzo.RTE.mazUnreachableError)
-- Builtin.ByteString.replicateByte
agdaReplicateByte ::
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Maybe.T_Maybe_10
    () MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6
agdaReplicateByte = coe d_replicateByte_298
d_replicateByte_298 ::
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6
d_replicateByte_298 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         _ | coe geqInt (coe v0) (coe (0 :: Integer)) ->
             case coe v1 of
               _ | coe geqInt (coe v1) (coe (0 :: Integer)) ->
                   let v3
                         = coe
                             MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
                             (\ v3 ->
                                coe
                                  MAlonzo.Code.Data.Nat.Properties.du_'8804''7495''8658''8804'_2854
                                  (coe v0))
                             (coe
                                MAlonzo.Code.Data.Nat.Properties.du_'8804''8658''8804''7495'_2866)
                             (coe
                                MAlonzo.Code.Relation.Nullary.Decidable.Core.d_T'63'_72
                                (coe
                                   MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v0)
                                   (coe (8192 :: Integer)))) in
                   coe
                     (let v4
                            = coe
                                MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
                                (\ v4 ->
                                   coe
                                     MAlonzo.Code.Data.Nat.Properties.du_'8804''7495''8658''8804'_2854
                                     (coe addInt (coe (1 :: Integer)) (coe v1)))
                                (coe
                                   MAlonzo.Code.Data.Nat.Properties.du_'8804''8658''8804''7495'_2866)
                                (coe
                                   MAlonzo.Code.Relation.Nullary.Decidable.Core.d_T'63'_72
                                   (coe
                                      MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                                      (coe addInt (coe (1 :: Integer)) (coe v1))
                                      (coe
                                         MAlonzo.Code.Data.Nat.Base.d__'94'__276
                                         (coe (2 :: Integer)) (coe (8 :: Integer))))) in
                      coe
                        (case coe v3 of
                           MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v5 v6
                             -> case coe v5 of
                                  MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                    -> case coe v6 of
                                         MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v7
                                           -> case coe v4 of
                                                MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v8 v9
                                                  -> case coe v8 of
                                                       MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                                         -> case coe v9 of
                                                              MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v10
                                                                -> coe
                                                                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                                     (coe
                                                                        MAlonzo.Code.Builtin.ByteString.Base.d_replicate_180
                                                                        (coe v0)
                                                                        (coe
                                                                           MAlonzo.Code.Builtin.Binary.du_natToByte_120
                                                                           (coe v1)))
                                                              _ -> coe
                                                                     MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                                                       _ -> coe
                                                              MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                                  _ -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                           _ -> MAlonzo.RTE.mazUnreachableError))
               _ -> coe v2
         _ -> coe v2)
