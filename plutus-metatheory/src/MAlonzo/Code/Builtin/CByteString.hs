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

module MAlonzo.Code.Builtin.CByteString where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Builtin.Binary
import qualified MAlonzo.Code.Builtin.ByteString.Base
import qualified MAlonzo.Code.Data.Empty
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Builtin.CByteString.maxLength
d_maxLength_4 :: Integer
d_maxLength_4 = coe (65536 :: Integer)
-- Builtin.CByteString.CByteString
d_CByteString_6 = ()
newtype T_CByteString_6
  = C_cBS_10 MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6
-- Builtin.CByteString.toByteString
d_toByteString_12 ::
  T_CByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6
d_toByteString_12 v0
  = case coe v0 of
      C_cBS_10 v1 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.CByteString.mkCByteString
d_mkCByteString_16 ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  Maybe T_CByteString_6
d_mkCByteString_16 v0
  = let v1
          = coe
              MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
              (\ v1 ->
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
                    (coe d_maxLength_4))) in
    coe
      (case coe v1 of
         MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v2 v3
           -> if coe v2
                then coe
                       seq (coe v3)
                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_cBS_10 v0))
                else coe
                       seq (coe v3) (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
         _ -> MAlonzo.RTE.mazUnreachableError)
-- Builtin.CByteString.mkCByteString-sound
d_mkCByteString'45'sound_34 ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  T_CByteString_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mkCByteString'45'sound_34 = erased
-- Builtin.CByteString.mkCByteString-complete
d_mkCByteString'45'complete_46 ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_mkCByteString'45'complete_46 v0 ~v1
  = du_mkCByteString'45'complete_46 v0
du_mkCByteString'45'complete_46 ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_mkCByteString'45'complete_46 v0
  = let v1
          = coe
              MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
              (\ v1 ->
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
                    (coe d_maxLength_4))) in
    coe
      (case coe v1 of
         MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v2 v3
           -> if coe v2
                then coe
                       seq (coe v3)
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe C_cBS_10 v0)
                          erased)
                else coe
                       seq (coe v3) (coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12)
         _ -> MAlonzo.RTE.mazUnreachableError)
-- Builtin.CByteString.mkCByteString-nothing
d_mkCByteString'45'nothing_70 ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mkCByteString'45'nothing_70 = erased
-- Builtin.CByteString.length-replicate
d_length'45'replicate_94 ::
  Integer ->
  MAlonzo.Code.Builtin.Binary.T_Byte_46 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_length'45'replicate_94 = erased
