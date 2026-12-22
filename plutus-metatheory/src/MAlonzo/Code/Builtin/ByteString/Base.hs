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

module MAlonzo.Code.Builtin.ByteString.Base where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Char
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Nat
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Builtin.Binary
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Bool.Properties
import qualified MAlonzo.Code.Data.Fin.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Data.Vec.Base
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core
import qualified MAlonzo.Code.Relation.Nullary.Reflects

import FFI.ByteString
-- Builtin.ByteString.Base.ByteString
d_ByteString_6 = ()
type T_ByteString_6 = ByteString
pattern C_'91''93'_8 = BSNil
pattern C__'8759'__10 a0 a1 = BSCons a0 a1
check_'91''93'_8 :: T_ByteString_6
check_'91''93'_8 = BSNil
check__'8759'__10 ::
  MAlonzo.Code.Builtin.Binary.T_Byte_46 ->
  T_ByteString_6 -> T_ByteString_6
check__'8759'__10 = BSCons
cover_ByteString_6 :: ByteString -> ()
cover_ByteString_6 x
  = case x of
      BSNil -> ()
      BSCons _ _ -> ()
-- Builtin.ByteString.Base.hexDigit
d_hexDigit_12 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 -> Maybe Integer
d_hexDigit_12 v0
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe d_between_20 (coe v0) (coe '0') (coe '9'))
      (coe
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
         (coe
            MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
            (coe MAlonzo.Code.Agda.Builtin.Char.d_primCharToNat_28 v0)
            (coe MAlonzo.Code.Agda.Builtin.Char.d_primCharToNat_28 '0')))
      (coe
         MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
         (coe d_between_20 (coe v0) (coe 'a') (coe 'f'))
         (coe
            MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
            (coe
               addInt (coe (10 :: Integer))
               (coe
                  MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                  (coe MAlonzo.Code.Agda.Builtin.Char.d_primCharToNat_28 v0)
                  (coe MAlonzo.Code.Agda.Builtin.Char.d_primCharToNat_28 'a'))))
         (coe
            MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
            (coe d_between_20 (coe v0) (coe 'A') (coe 'F'))
            (coe
               MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
               (coe
                  addInt (coe (10 :: Integer))
                  (coe
                     MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                     (coe MAlonzo.Code.Agda.Builtin.Char.d_primCharToNat_28 v0)
                     (coe MAlonzo.Code.Agda.Builtin.Char.d_primCharToNat_28 'A'))))
            (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)))
-- Builtin.ByteString.Base._.between
d_between_20 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 -> Bool
d_between_20 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
         (coe MAlonzo.Code.Agda.Builtin.Char.d_primCharToNat_28 v1)
         (coe MAlonzo.Code.Agda.Builtin.Char.d_primCharToNat_28 v0))
      (coe
         MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
         (coe MAlonzo.Code.Agda.Builtin.Char.d_primCharToNat_28 v0)
         (coe MAlonzo.Code.Agda.Builtin.Char.d_primCharToNat_28 v2))
-- Builtin.ByteString.Base.hexByte
d_hexByte_26 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  Maybe MAlonzo.Code.Builtin.Binary.T_Byte_46
d_hexByte_26 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe d_hexDigit_12 (coe v0))
      (coe
         (\ v2 ->
            coe
              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
              (coe d_hexDigit_12 (coe v1))
              (coe
                 (\ v3 ->
                    coe
                      du_toByte_36
                      (coe
                         addInt (coe mulInt (coe (16 :: Integer)) (coe v2)) (coe v3))))))
-- Builtin.ByteString.Base._.toByte
d_toByte_36 ::
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  MAlonzo.Code.Agda.Builtin.Char.T_Char_6 ->
  Integer -> Maybe MAlonzo.Code.Builtin.Binary.T_Byte_46
d_toByte_36 ~v0 ~v1 v2 = du_toByte_36 v2
du_toByte_36 ::
  Integer -> Maybe MAlonzo.Code.Builtin.Binary.T_Byte_46
du_toByte_36 v0
  = let v1
          = coe
              MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
              (\ v1 ->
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
      (case coe v1 of
         MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v2 v3
           -> if coe v2
                then coe
                       seq (coe v3)
                       (coe
                          MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                          (coe MAlonzo.Code.Builtin.Binary.du_natToByte_120 (coe v0)))
                else coe
                       seq (coe v3) (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
         _ -> MAlonzo.RTE.mazUnreachableError)
-- Builtin.ByteString.Base.fromHexDigits
d_fromHexDigits_54 ::
  [MAlonzo.Code.Agda.Builtin.Char.T_Char_6] -> Maybe T_ByteString_6
d_fromHexDigits_54 v0
  = case coe v0 of
      []
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_'91''93'_8)
      (:) v1 v2
        -> case coe v2 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             (:) v3 v4
               -> coe
                    MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                    (coe d_hexByte_26 (coe v1) (coe v3))
                    (coe
                       (\ v5 ->
                          coe
                            MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                            (coe d_fromHexDigits_54 (coe v4))
                            (coe
                               (\ v6 ->
                                  coe
                                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                    (coe C__'8759'__10 (coe v5) (coe v6))))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.ByteString.Base.fromHex
d_fromHex_66 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 -> Maybe T_ByteString_6
d_fromHex_66 v0
  = coe
      d_fromHexDigits_54
      (coe MAlonzo.Code.Agda.Builtin.String.d_primStringToList_12 v0)
-- Builtin.ByteString.Base.mkByteString
d_mkByteString_70 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 -> T_ByteString_6
d_mkByteString_70 v0
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_fromMaybe_46 (coe C_'91''93'_8)
      (d_fromHex_66 (coe v0))
-- Builtin.ByteString.Base._≟_
d__'8799'__78 ::
  T_ByteString_6 ->
  T_ByteString_6 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d__'8799'__78 v0 v1
  = case coe v0 of
      C_'91''93'_8
        -> case coe v1 of
             C_'91''93'_8
               -> coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                    (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                    (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 erased)
             C__'8759'__10 v2 v3
               -> coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                    (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                    (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
             _ -> MAlonzo.RTE.mazUnreachableError
      C__'8759'__10 v2 v3
        -> case coe v1 of
             C_'91''93'_8
               -> coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                    (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                    (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
             C__'8759'__10 v4 v5
               -> let v6
                        = coe
                            MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
                            erased
                            (coe
                               (\ v6 ->
                                  coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                          (coe
                                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                             (coe
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                                (coe
                                                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                   erased
                                                   (coe
                                                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                      erased erased))))))))
                            (coe
                               MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
                               (coe
                                  MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                                  (coe MAlonzo.Code.Builtin.Binary.d_b'8321'_64 (coe v2))
                                  (coe MAlonzo.Code.Builtin.Binary.d_b'8321'_64 (coe v4)))
                               (coe
                                  MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
                                  (coe
                                     MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                                     (coe MAlonzo.Code.Builtin.Binary.d_b'8322'_66 (coe v2))
                                     (coe MAlonzo.Code.Builtin.Binary.d_b'8322'_66 (coe v4)))
                                  (coe
                                     MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
                                     (coe
                                        MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                                        (coe MAlonzo.Code.Builtin.Binary.d_b'8323'_68 (coe v2))
                                        (coe MAlonzo.Code.Builtin.Binary.d_b'8323'_68 (coe v4)))
                                     (coe
                                        MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
                                        (coe
                                           MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                                           (coe MAlonzo.Code.Builtin.Binary.d_b'8324'_70 (coe v2))
                                           (coe MAlonzo.Code.Builtin.Binary.d_b'8324'_70 (coe v4)))
                                        (coe
                                           MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
                                           (coe
                                              MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                                              (coe
                                                 MAlonzo.Code.Builtin.Binary.d_b'8325'_72 (coe v2))
                                              (coe
                                                 MAlonzo.Code.Builtin.Binary.d_b'8325'_72 (coe v4)))
                                           (coe
                                              MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
                                              (coe
                                                 MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                                                 (coe
                                                    MAlonzo.Code.Builtin.Binary.d_b'8326'_74
                                                    (coe v2))
                                                 (coe
                                                    MAlonzo.Code.Builtin.Binary.d_b'8326'_74
                                                    (coe v4)))
                                              (coe
                                                 MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
                                                 (coe
                                                    MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                                                    (coe
                                                       MAlonzo.Code.Builtin.Binary.d_b'8327'_76
                                                       (coe v2))
                                                    (coe
                                                       MAlonzo.Code.Builtin.Binary.d_b'8327'_76
                                                       (coe v4)))
                                                 (coe
                                                    MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                                                    (coe
                                                       MAlonzo.Code.Builtin.Binary.d_b'8328'_78
                                                       (coe v2))
                                                    (coe
                                                       MAlonzo.Code.Builtin.Binary.d_b'8328'_78
                                                       (coe v4)))))))))) in
                  coe
                    (case coe v6 of
                       MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v7 v8
                         -> if coe v7
                              then coe
                                     seq (coe v8)
                                     (coe
                                        MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
                                        erased erased (coe d__'8799'__78 (coe v3) (coe v5)))
                              else coe
                                     seq (coe v8)
                                     (coe
                                        MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                                        (coe v7)
                                        (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26))
                       _ -> MAlonzo.RTE.mazUnreachableError)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.ByteString.Base._++_
d__'43''43'__116 ::
  T_ByteString_6 -> T_ByteString_6 -> T_ByteString_6
d__'43''43'__116 v0 v1
  = case coe v0 of
      C_'91''93'_8 -> coe v1
      C__'8759'__10 v2 v3
        -> coe
             C__'8759'__10 (coe v2) (coe d__'43''43'__116 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.ByteString.Base.length
d_length_126 :: T_ByteString_6 -> Integer
d_length_126 v0
  = case coe v0 of
      C_'91''93'_8 -> coe (0 :: Integer)
      C__'8759'__10 v1 v2
        -> coe addInt (coe (1 :: Integer)) (coe d_length_126 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.ByteString.Base.take
d_take_130 :: Integer -> T_ByteString_6 -> T_ByteString_6
d_take_130 v0 v1
  = case coe v0 of
      0 -> coe C_'91''93'_8
      _ -> let v2 = subInt (coe v0) (coe (1 :: Integer)) in
           coe
             (case coe v1 of
                C_'91''93'_8 -> coe v1
                C__'8759'__10 v3 v4
                  -> coe C__'8759'__10 (coe v3) (coe d_take_130 (coe v2) (coe v4))
                _ -> MAlonzo.RTE.mazUnreachableError)
-- Builtin.ByteString.Base.drop
d_drop_140 :: Integer -> T_ByteString_6 -> T_ByteString_6
d_drop_140 v0 v1
  = case coe v0 of
      0 -> coe v1
      _ -> let v2 = subInt (coe v0) (coe (1 :: Integer)) in
           coe
             (case coe v1 of
                C_'91''93'_8 -> coe v1
                C__'8759'__10 v3 v4 -> coe d_drop_140 (coe v2) (coe v4)
                _ -> MAlonzo.RTE.mazUnreachableError)
-- Builtin.ByteString.Base.index
d_index_150 ::
  Integer ->
  T_ByteString_6 -> Maybe MAlonzo.Code.Builtin.Binary.T_Byte_46
d_index_150 v0 v1
  = case coe v1 of
      C_'91''93'_8 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C__'8759'__10 v2 v3
        -> case coe v0 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v0) (coe (1 :: Integer)) in
                  coe (coe d_index_150 (coe v4) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.ByteString.Base.reverseAcc
d_reverseAcc_158 ::
  T_ByteString_6 -> T_ByteString_6 -> T_ByteString_6
d_reverseAcc_158 v0 v1
  = case coe v1 of
      C_'91''93'_8 -> coe v0
      C__'8759'__10 v2 v3
        -> coe
             d_reverseAcc_158 (coe C__'8759'__10 (coe v2) (coe v0)) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.ByteString.Base.reverse
d_reverse_168 :: T_ByteString_6 -> T_ByteString_6
d_reverse_168 = coe d_reverseAcc_158 (coe C_'91''93'_8)
-- Builtin.ByteString.Base.map
d_map_170 ::
  (MAlonzo.Code.Builtin.Binary.T_Byte_46 ->
   MAlonzo.Code.Builtin.Binary.T_Byte_46) ->
  T_ByteString_6 -> T_ByteString_6
d_map_170 v0 v1
  = case coe v1 of
      C_'91''93'_8 -> coe v1
      C__'8759'__10 v2 v3
        -> coe C__'8759'__10 (coe v0 v2) (coe d_map_170 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.ByteString.Base.replicate
d_replicate_180 ::
  Integer -> MAlonzo.Code.Builtin.Binary.T_Byte_46 -> T_ByteString_6
d_replicate_180 v0 v1
  = case coe v0 of
      0 -> coe C_'91''93'_8
      _ -> let v2 = subInt (coe v0) (coe (1 :: Integer)) in
           coe
             (coe
                C__'8759'__10 (coe v1) (coe d_replicate_180 (coe v2) (coe v1)))
-- Builtin.ByteString.Base.padTo
d_padTo_190 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28 ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28
d_padTo_190 v0 ~v1 v2 = du_padTo_190 v0 v2
du_padTo_190 ::
  Integer ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28 ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28
du_padTo_190 v0 v1
  = case coe v0 of
      0 -> coe MAlonzo.Code.Data.Vec.Base.C_'91''93'_32
      _ -> let v2 = subInt (coe v0) (coe (1 :: Integer)) in
           coe
             (case coe v1 of
                MAlonzo.Code.Data.Vec.Base.C_'91''93'_32
                  -> coe
                       MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                       (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                       (coe du_padTo_190 (coe v2) (coe v1))
                MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v4 v5
                  -> coe
                       MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v4
                       (coe du_padTo_190 (coe v2) (coe v5))
                _ -> MAlonzo.RTE.mazUnreachableError)
-- Builtin.ByteString.Base.bitsToByteStringLE
d_bitsToByteStringLE_202 ::
  Integer -> MAlonzo.Code.Data.Vec.Base.T_Vec_28 -> T_ByteString_6
d_bitsToByteStringLE_202 v0 v1
  = let v2
          = coe
              C__'8759'__10
              (coe
                 MAlonzo.Code.Builtin.Binary.d_bitsToByte_82
                 (coe du_padTo_190 (coe (8 :: Integer)) (coe v1)))
              (coe C_'91''93'_8) in
    coe
      (case coe v1 of
         MAlonzo.Code.Data.Vec.Base.C_'91''93'_32 -> coe C_'91''93'_8
         MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v4 v5
           -> case coe v0 of
                _ | coe geqInt (coe v0) (coe (1 :: Integer)) ->
                    case coe v5 of
                      MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v7 v8
                        -> case coe v0 of
                             _ | coe geqInt (coe v0) (coe (2 :: Integer)) ->
                                 case coe v8 of
                                   MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v10 v11
                                     -> case coe v0 of
                                          _ | coe geqInt (coe v0) (coe (3 :: Integer)) ->
                                              case coe v11 of
                                                MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v13 v14
                                                  -> case coe v0 of
                                                       _ | coe
                                                             geqInt (coe v0) (coe (4 :: Integer)) ->
                                                           case coe v14 of
                                                             MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v16 v17
                                                               -> case coe v0 of
                                                                    _ | coe
                                                                          geqInt (coe v0)
                                                                          (coe (5 :: Integer)) ->
                                                                        case coe v17 of
                                                                          MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v19 v20
                                                                            -> case coe v0 of
                                                                                 _ | coe
                                                                                       geqInt
                                                                                       (coe v0)
                                                                                       (coe
                                                                                          (6 ::
                                                                                             Integer)) ->
                                                                                     case coe v20 of
                                                                                       MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v22 v23
                                                                                         -> case coe
                                                                                                   v0 of
                                                                                              _ | coe
                                                                                                    geqInt
                                                                                                    (coe
                                                                                                       v0)
                                                                                                    (coe
                                                                                                       (7 ::
                                                                                                          Integer)) ->
                                                                                                  case coe
                                                                                                         v23 of
                                                                                                    MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v25 v26
                                                                                                      -> case coe
                                                                                                                v0 of
                                                                                                           _ | coe
                                                                                                                 geqInt
                                                                                                                 (coe
                                                                                                                    v0)
                                                                                                                 (coe
                                                                                                                    (8 ::
                                                                                                                       Integer)) ->
                                                                                                               let v27
                                                                                                                     = subInt
                                                                                                                         (coe
                                                                                                                            v0)
                                                                                                                         (coe
                                                                                                                            (8 ::
                                                                                                                               Integer)) in
                                                                                                               coe
                                                                                                                 (coe
                                                                                                                    C__'8759'__10
                                                                                                                    (coe
                                                                                                                       MAlonzo.Code.Builtin.Binary.d_bitsToByte_82
                                                                                                                       (coe
                                                                                                                          MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                                                          v4
                                                                                                                          (coe
                                                                                                                             MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                                                             v7
                                                                                                                             (coe
                                                                                                                                MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                                                                v10
                                                                                                                                (coe
                                                                                                                                   MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                                                                   v13
                                                                                                                                   (coe
                                                                                                                                      MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                                                                      v16
                                                                                                                                      (coe
                                                                                                                                         MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                                                                         v19
                                                                                                                                         (coe
                                                                                                                                            MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                                                                            v22
                                                                                                                                            (coe
                                                                                                                                               MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                                                                               v25
                                                                                                                                               (coe
                                                                                                                                                  MAlonzo.Code.Data.Vec.Base.C_'91''93'_32))))))))))
                                                                                                                    (coe
                                                                                                                       d_bitsToByteStringLE_202
                                                                                                                       (coe
                                                                                                                          v27)
                                                                                                                       (coe
                                                                                                                          v26)))
                                                                                                           _ -> coe
                                                                                                                  v2
                                                                                                    _ -> coe
                                                                                                           v2
                                                                                              _ -> coe
                                                                                                     v2
                                                                                       _ -> coe v2
                                                                                 _ -> coe v2
                                                                          _ -> coe v2
                                                                    _ -> coe v2
                                                             _ -> coe v2
                                                       _ -> coe v2
                                                _ -> coe v2
                                          _ -> coe v2
                                   _ -> coe v2
                             _ -> coe v2
                      _ -> coe v2
                _ -> coe v2
         _ -> MAlonzo.RTE.mazUnreachableError)
-- Builtin.ByteString.Base.natToByteStringLE
d_natToByteStringLE_226 ::
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 -> T_ByteString_6
d_natToByteStringLE_226 v0 ~v1 = du_natToByteStringLE_226 v0
du_natToByteStringLE_226 :: Integer -> T_ByteString_6
du_natToByteStringLE_226 v0
  = coe
      d_bitsToByteStringLE_202
      (coe
         MAlonzo.Code.Builtin.Binary.d_len_38
         (coe MAlonzo.Code.Builtin.Binary.d_binaryOf_446 (coe v0)))
      (coe
         MAlonzo.Code.Builtin.Binary.d_bits_40
         (coe MAlonzo.Code.Builtin.Binary.d_binaryOf_446 (coe v0)))
-- Builtin.ByteString.Base.natToByteStringLenLE
d_natToByteStringLenLE_234 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 -> T_ByteString_6
d_natToByteStringLenLE_234 v0 v1 ~v2
  = du_natToByteStringLenLE_234 v0 v1
du_natToByteStringLenLE_234 :: Integer -> Integer -> T_ByteString_6
du_natToByteStringLenLE_234 v0 v1
  = coe
      d_bitsToByteStringLE_202
      (coe
         MAlonzo.Code.Builtin.Binary.d_len_38
         (coe
            MAlonzo.Code.Builtin.Binary.du_binaryOfLen_436
            (coe mulInt (coe (8 :: Integer)) (coe v0)) (coe v1)))
      (coe
         MAlonzo.Code.Builtin.Binary.d_bits_40
         (coe
            MAlonzo.Code.Builtin.Binary.du_binaryOfLen_436
            (coe mulInt (coe (8 :: Integer)) (coe v0)) (coe v1)))
-- Builtin.ByteString.Base.natToByteStringBE
d_natToByteStringBE_244 ::
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 -> T_ByteString_6
d_natToByteStringBE_244 v0 ~v1 = du_natToByteStringBE_244 v0
du_natToByteStringBE_244 :: Integer -> T_ByteString_6
du_natToByteStringBE_244 v0
  = coe d_reverse_168 (coe du_natToByteStringLE_226 (coe v0))
-- Builtin.ByteString.Base.natToByteStringLenBE
d_natToByteStringLenBE_254 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 -> T_ByteString_6
d_natToByteStringLenBE_254 v0 v1 ~v2
  = du_natToByteStringLenBE_254 v0 v1
du_natToByteStringLenBE_254 :: Integer -> Integer -> T_ByteString_6
du_natToByteStringLenBE_254 v0 v1
  = coe
      d_reverse_168 (coe du_natToByteStringLenLE_234 (coe v0) (coe v1))
-- Builtin.ByteString.Base.byteStringToNatLE
d_byteStringToNatLE_262 :: T_ByteString_6 -> Integer
d_byteStringToNatLE_262 v0
  = case coe v0 of
      C_'91''93'_8 -> coe (0 :: Integer)
      C__'8759'__10 v1 v2
        -> coe
             addInt (coe MAlonzo.Code.Builtin.Binary.d_byteToNat_124 (coe v1))
             (coe
                mulInt (coe (256 :: Integer))
                (coe d_byteStringToNatLE_262 (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.ByteString.Base.byteStringToNatBE
d_byteStringToNatBE_268 :: T_ByteString_6 -> Integer
d_byteStringToNatBE_268 v0
  = coe d_byteStringToNatLE_262 (coe d_reverse_168 v0)
-- Builtin.ByteString.Base.reverseVecAcc
d_reverseVecAcc_278 ::
  () ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28 ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28 ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28
d_reverseVecAcc_278 ~v0 ~v1 ~v2 v3 ~v4 v5 v6
  = du_reverseVecAcc_278 v3 v5 v6
du_reverseVecAcc_278 ::
  Integer ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28 ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28 ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28
du_reverseVecAcc_278 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Data.Vec.Base.C_'91''93'_32
        -> coe MAlonzo.Code.Data.Vec.Base.du_cast_168 (coe v0) (coe v2)
      MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v4 v5
        -> coe
             du_reverseVecAcc_278 (coe v0) (coe v5)
             (coe MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v4 v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.ByteString.Base.reverseVec
d_reverseVec_298 ::
  () ->
  Integer ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28 ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28
d_reverseVec_298 ~v0 v1 v2 = du_reverseVec_298 v1 v2
du_reverseVec_298 ::
  Integer ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28 ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28
du_reverseVec_298 v0 v1
  = coe
      du_reverseVecAcc_278 (coe v0) (coe v1)
      (coe MAlonzo.Code.Data.Vec.Base.C_'91''93'_32)
-- Builtin.ByteString.Base.toVec
d_toVec_306 ::
  T_ByteString_6 -> MAlonzo.Code.Data.Vec.Base.T_Vec_28
d_toVec_306 v0
  = case coe v0 of
      C_'91''93'_8 -> coe MAlonzo.Code.Data.Vec.Base.C_'91''93'_32
      C__'8759'__10 v1 v2
        -> coe
             MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v1 (d_toVec_306 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.ByteString.Base.fromVec
d_fromVec_314 ::
  Integer -> MAlonzo.Code.Data.Vec.Base.T_Vec_28 -> T_ByteString_6
d_fromVec_314 ~v0 v1 = du_fromVec_314 v1
du_fromVec_314 ::
  MAlonzo.Code.Data.Vec.Base.T_Vec_28 -> T_ByteString_6
du_fromVec_314 v0
  = case coe v0 of
      MAlonzo.Code.Data.Vec.Base.C_'91''93'_32 -> coe C_'91''93'_8
      MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v2 v3
        -> coe C__'8759'__10 (coe v2) (coe du_fromVec_314 (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.ByteString.Base.toBits
d_toBits_322 ::
  T_ByteString_6 -> MAlonzo.Code.Data.Vec.Base.T_Vec_28
d_toBits_322 v0
  = coe
      MAlonzo.Code.Data.Vec.Base.du_concat_198
      (coe
         MAlonzo.Code.Data.Vec.Base.du_map_178
         (coe MAlonzo.Code.Builtin.Binary.d_byteToBits_100)
         (coe
            du_reverseVec_298 (coe d_length_126 (coe v0))
            (coe d_toVec_306 (coe v0))))
-- Builtin.ByteString.Base.groupBytes
d_groupBytes_328 ::
  Integer ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28 ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28
d_groupBytes_328 v0 v1
  = case coe v0 of
      0 -> coe
             seq (coe v1) (coe MAlonzo.Code.Data.Vec.Base.C_'91''93'_32)
      _ -> let v2 = subInt (coe v0) (coe (1 :: Integer)) in
           coe
             (case coe v1 of
                MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v4 v5
                  -> case coe v5 of
                       MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v7 v8
                         -> case coe v8 of
                              MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v10 v11
                                -> case coe v11 of
                                     MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v13 v14
                                       -> case coe v14 of
                                            MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v16 v17
                                              -> case coe v17 of
                                                   MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v19 v20
                                                     -> case coe v20 of
                                                          MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v22 v23
                                                            -> case coe v23 of
                                                                 MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v25 v26
                                                                   -> coe
                                                                        MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                        (MAlonzo.Code.Builtin.Binary.d_bitsToByte_82
                                                                           (coe
                                                                              MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                              v4
                                                                              (coe
                                                                                 MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                 v7
                                                                                 (coe
                                                                                    MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                    v10
                                                                                    (coe
                                                                                       MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                       v13
                                                                                       (coe
                                                                                          MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                          v16
                                                                                          (coe
                                                                                             MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                             v19
                                                                                             (coe
                                                                                                MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                                v22
                                                                                                (coe
                                                                                                   MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                                   v25
                                                                                                   (coe
                                                                                                      MAlonzo.Code.Data.Vec.Base.C_'91''93'_32))))))))))
                                                                        (d_groupBytes_328
                                                                           (coe v2) (coe v26))
                                                                 _ -> MAlonzo.RTE.mazUnreachableError
                                                          _ -> MAlonzo.RTE.mazUnreachableError
                                                   _ -> MAlonzo.RTE.mazUnreachableError
                                            _ -> MAlonzo.RTE.mazUnreachableError
                                     _ -> MAlonzo.RTE.mazUnreachableError
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> MAlonzo.RTE.mazUnreachableError
                _ -> MAlonzo.RTE.mazUnreachableError)
-- Builtin.ByteString.Base.fromBits
d_fromBits_352 ::
  Integer -> MAlonzo.Code.Data.Vec.Base.T_Vec_28 -> T_ByteString_6
d_fromBits_352 v0 v1
  = coe
      du_fromVec_314
      (coe
         du_reverseVec_298 (coe v0)
         (coe d_groupBytes_328 (coe v0) (coe v1)))
-- Builtin.ByteString.Base.onBits
d_onBits_360 ::
  (Integer ->
   MAlonzo.Code.Data.Vec.Base.T_Vec_28 ->
   MAlonzo.Code.Data.Vec.Base.T_Vec_28) ->
  T_ByteString_6 -> T_ByteString_6
d_onBits_360 v0 v1
  = coe
      d_fromBits_352 (coe d_length_126 (coe v1))
      (coe
         v0 (mulInt (coe d_length_126 (coe v1)) (coe (8 :: Integer)))
         (d_toBits_322 (coe v1)))
-- Builtin.ByteString.Base.dropBits
d_dropBits_370 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28 ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28
d_dropBits_370 ~v0 v1 v2 = du_dropBits_370 v1 v2
du_dropBits_370 ::
  Integer ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28 ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28
du_dropBits_370 v0 v1
  = case coe v0 of
      0 -> coe v1
      _ -> let v2 = subInt (coe v0) (coe (1 :: Integer)) in
           coe
             (case coe v1 of
                MAlonzo.Code.Data.Vec.Base.C_'91''93'_32 -> coe v1
                MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v4 v5
                  -> coe du_dropBits_370 (coe v2) (coe v5)
                _ -> MAlonzo.RTE.mazUnreachableError)
-- Builtin.ByteString.Base.shiftLeft
d_shiftLeft_380 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28 ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28
d_shiftLeft_380 v0 v1 v2
  = coe
      du_padTo_190 (coe v0)
      (coe
         MAlonzo.Code.Data.Vec.Base.du__'43''43'__188
         (coe
            MAlonzo.Code.Data.Vec.Base.du_replicate_444 (coe v1)
            (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
         (coe v2))
-- Builtin.ByteString.Base.shiftRight
d_shiftRight_390 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28 ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28
d_shiftRight_390 v0 v1 v2
  = coe du_padTo_190 (coe v0) (coe du_dropBits_370 (coe v1) (coe v2))
-- Builtin.ByteString.Base.rotateRight
d_rotateRight_400 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28 ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28
d_rotateRight_400 v0 v1 v2
  = case coe v0 of
      0 -> coe v2
      _ -> coe
             du_padTo_190 (coe v0)
             (coe
                MAlonzo.Code.Data.Vec.Base.du__'43''43'__188
                (coe
                   du_dropBits_370
                   (coe MAlonzo.Code.Data.Nat.Base.du__'37'__330 (coe v1) (coe v0))
                   (coe v2))
                (coe v2))
-- Builtin.ByteString.Base.rotateLeft
d_rotateLeft_412 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28 ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28
d_rotateLeft_412 v0 v1 v2
  = case coe v0 of
      0 -> coe v2
      _ -> coe
             d_rotateRight_400 (coe v0)
             (coe
                MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 v0
                (coe MAlonzo.Code.Data.Nat.Base.du__'37'__330 (coe v1) (coe v0)))
             (coe v2)
-- Builtin.ByteString.Base.popCount
d_popCount_424 ::
  Integer -> MAlonzo.Code.Data.Vec.Base.T_Vec_28 -> Integer
d_popCount_424 ~v0 v1 = du_popCount_424 v1
du_popCount_424 :: MAlonzo.Code.Data.Vec.Base.T_Vec_28 -> Integer
du_popCount_424 v0
  = case coe v0 of
      MAlonzo.Code.Data.Vec.Base.C_'91''93'_32 -> coe (0 :: Integer)
      MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v2 v3
        -> coe
             addInt (coe du_popCount_424 (coe v3))
             (coe MAlonzo.Code.Builtin.Binary.d_bitVal_8 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.ByteString.Base.findFirstSet
d_findFirstSet_432 ::
  Integer ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28 ->
  Maybe MAlonzo.Code.Data.Fin.Base.T_Fin_10
d_findFirstSet_432 ~v0 v1 = du_findFirstSet_432 v1
du_findFirstSet_432 ::
  MAlonzo.Code.Data.Vec.Base.T_Vec_28 ->
  Maybe MAlonzo.Code.Data.Fin.Base.T_Fin_10
du_findFirstSet_432 v0
  = case coe v0 of
      MAlonzo.Code.Data.Vec.Base.C_'91''93'_32
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v2 v3
        -> if coe v2
             then coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe MAlonzo.Code.Data.Fin.Base.C_zero_12)
             else (let v4 = coe du_findFirstSet_432 (coe v3) in
                   coe
                     (case coe v4 of
                        MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
                          -> coe
                               MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                               (coe MAlonzo.Code.Data.Fin.Base.C_suc_16 v5)
                        MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v4
                        _ -> MAlonzo.RTE.mazUnreachableError))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.ByteString.Base.setBits
d_setBits_448 ::
  Integer ->
  [MAlonzo.Code.Data.Fin.Base.T_Fin_10] ->
  Bool ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28 ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28
d_setBits_448 ~v0 v1 v2 v3 = du_setBits_448 v1 v2 v3
du_setBits_448 ::
  [MAlonzo.Code.Data.Fin.Base.T_Fin_10] ->
  Bool ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28 ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28
du_setBits_448 v0 v1 v2
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v3 v4 ->
            coe
              MAlonzo.Code.Data.Vec.Base.du__'91'_'93''8788'__158 (coe v4)
              (coe v3) (coe v1)))
      (coe v2) (coe v0)
-- Builtin.ByteString.Base.zipWithExtend
d_zipWithExtend_464 ::
  (MAlonzo.Code.Builtin.Binary.T_Byte_46 ->
   MAlonzo.Code.Builtin.Binary.T_Byte_46 ->
   MAlonzo.Code.Builtin.Binary.T_Byte_46) ->
  Bool ->
  MAlonzo.Code.Builtin.Binary.T_Byte_46 ->
  T_ByteString_6 -> T_ByteString_6 -> T_ByteString_6
d_zipWithExtend_464 v0 v1 v2 v3 v4
  = case coe v3 of
      C_'91''93'_8
        -> case coe v4 of
             C_'91''93'_8 -> coe v4
             C__'8759'__10 v5 v6
               -> if coe v1
                    then coe
                           C__'8759'__10 (coe v0 v2 v5)
                           (coe
                              d_zipWithExtend_464 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6))
                    else coe v3
             _ -> MAlonzo.RTE.mazUnreachableError
      C__'8759'__10 v5 v6
        -> case coe v4 of
             C_'91''93'_8
               -> if coe v1
                    then coe
                           C__'8759'__10 (coe v0 v5 v2)
                           (coe
                              d_zipWithExtend_464 (coe v0) (coe v1) (coe v2) (coe v6) (coe v4))
                    else coe v4
             C__'8759'__10 v7 v8
               -> coe
                    C__'8759'__10 (coe v0 v5 v7)
                    (coe
                       d_zipWithExtend_464 (coe v0) (coe v1) (coe v2) (coe v6) (coe v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.ByteString.Base.bitAnd
d_bitAnd_510 ::
  Bool -> T_ByteString_6 -> T_ByteString_6 -> T_ByteString_6
d_bitAnd_510 v0
  = coe
      d_zipWithExtend_464
      (coe
         MAlonzo.Code.Builtin.Binary.d_zipWithByte_150
         (coe MAlonzo.Code.Data.Bool.Base.d__'8743'__24))
      (coe v0)
      (coe
         MAlonzo.Code.Builtin.Binary.d_fillByte_126
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
-- Builtin.ByteString.Base.bitOr
d_bitOr_514 ::
  Bool -> T_ByteString_6 -> T_ByteString_6 -> T_ByteString_6
d_bitOr_514 v0
  = coe
      d_zipWithExtend_464
      (coe
         MAlonzo.Code.Builtin.Binary.d_zipWithByte_150
         (coe MAlonzo.Code.Data.Bool.Base.d__'8744'__30))
      (coe v0)
      (coe
         MAlonzo.Code.Builtin.Binary.d_fillByte_126
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
-- Builtin.ByteString.Base.bitXor
d_bitXor_518 ::
  Bool -> T_ByteString_6 -> T_ByteString_6 -> T_ByteString_6
d_bitXor_518 v0
  = coe
      d_zipWithExtend_464
      (coe
         MAlonzo.Code.Builtin.Binary.d_zipWithByte_150
         (coe MAlonzo.Code.Data.Bool.Base.d__xor__36))
      (coe v0)
      (coe
         MAlonzo.Code.Builtin.Binary.d_fillByte_126
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
-- Builtin.ByteString.Base.complement
d_complement_522 :: T_ByteString_6 -> T_ByteString_6
d_complement_522
  = coe
      d_map_170
      (coe
         MAlonzo.Code.Builtin.Binary.d_mapByte_130
         (coe MAlonzo.Code.Data.Bool.Base.d_not_22))
-- Builtin.ByteString.Base.shift
d_shift_524 :: T_ByteString_6 -> Integer -> T_ByteString_6
d_shift_524 v0 v1
  = case coe v1 of
      _ | coe geqInt (coe v1) (coe (0 :: Integer)) ->
          coe
            d_onBits_360 (coe (\ v2 -> d_shiftLeft_380 (coe v2) (coe v1)))
            (coe v0)
      _ -> coe
             d_onBits_360
             (coe
                (\ v2 ->
                   d_shiftRight_390
                     (coe v2) (coe subInt (coe (0 :: Integer)) (coe v1))))
             (coe v0)
-- Builtin.ByteString.Base.rotate
d_rotate_534 :: T_ByteString_6 -> Integer -> T_ByteString_6
d_rotate_534 v0 v1
  = case coe v1 of
      _ | coe geqInt (coe v1) (coe (0 :: Integer)) ->
          coe
            d_onBits_360 (coe (\ v2 -> d_rotateLeft_412 (coe v2) (coe v1)))
            (coe v0)
      _ -> coe
             d_onBits_360
             (coe
                (\ v2 ->
                   d_rotateRight_400
                     (coe v2) (coe subInt (coe (0 :: Integer)) (coe v1))))
             (coe v0)
-- Builtin.ByteString.Base.countBits
d_countBits_544 :: T_ByteString_6 -> Integer
d_countBits_544 v0
  = coe du_popCount_424 (coe d_toBits_322 (coe v0))
-- Builtin.ByteString.Base.findFirstBit
d_findFirstBit_548 :: T_ByteString_6 -> Integer
d_findFirstBit_548 v0
  = let v1
          = coe
              du_findFirstSet_432
              (coe
                 MAlonzo.Code.Data.Vec.Base.du_concat_198
                 (coe
                    MAlonzo.Code.Data.Vec.Base.du_map_178
                    (coe MAlonzo.Code.Builtin.Binary.d_byteToBits_100)
                    (coe
                       du_reverseVecAcc_278 (coe d_length_126 (coe v0))
                       (coe d_toVec_306 (coe v0))
                       (coe MAlonzo.Code.Data.Vec.Base.C_'91''93'_32)))) in
    coe
      (case coe v1 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
           -> coe MAlonzo.Code.Data.Fin.Base.du_toℕ_18 (coe v2)
         MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe (-1 :: Integer)
         _ -> MAlonzo.RTE.mazUnreachableError)
