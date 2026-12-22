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

module MAlonzo.Code.Builtin.Binary where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Properties
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.DivMod
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Data.Vec.Base
import qualified MAlonzo.Code.Relation.Binary.PropositionalEquality.Core
import qualified MAlonzo.Code.Relation.Binary.Reasoning.Base.Triple
import qualified MAlonzo.Code.Relation.Binary.Reasoning.Syntax
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

import FFI.ByteString
-- Builtin.Binary.Bits
d_Bits_4 :: Integer -> ()
d_Bits_4 = erased
-- Builtin.Binary.bitVal
d_bitVal_8 :: Bool -> Integer
d_bitVal_8 v0
  = if coe v0 then coe (1 :: Integer) else coe (0 :: Integer)
-- Builtin.Binary.bitsToNat
d_bitsToNat_12 ::
  Integer -> MAlonzo.Code.Data.Vec.Base.T_Vec_28 -> Integer
d_bitsToNat_12 ~v0 v1 = du_bitsToNat_12 v1
du_bitsToNat_12 :: MAlonzo.Code.Data.Vec.Base.T_Vec_28 -> Integer
du_bitsToNat_12 v0
  = case coe v0 of
      MAlonzo.Code.Data.Vec.Base.C_'91''93'_32 -> coe (0 :: Integer)
      MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v2 v3
        -> coe
             addInt (coe d_bitVal_8 (coe v2))
             (coe mulInt (coe (2 :: Integer)) (coe du_bitsToNat_12 (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.Binary.natToBits
d_natToBits_20 ::
  Integer -> Integer -> MAlonzo.Code.Data.Vec.Base.T_Vec_28
d_natToBits_20 v0 v1
  = case coe v0 of
      0 -> coe MAlonzo.Code.Data.Vec.Base.C_'91''93'_32
      _ -> let v2 = subInt (coe v0) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                (eqInt
                   (coe
                      MAlonzo.Code.Data.Nat.Base.du__'37'__330 (coe v1)
                      (coe (2 :: Integer)))
                   (coe (1 :: Integer)))
                (let v3
                       = coe
                           MAlonzo.Code.Data.Nat.Base.du__'47'__318 (coe v1)
                           (coe (2 :: Integer)) in
                 coe (seq (coe v3) (coe d_natToBits_20 (coe v2) (coe v3)))))
-- Builtin.Binary.BinaryOf
d_BinaryOf_28 a0 = ()
data T_BinaryOf_28
  = C_binary_44 Integer MAlonzo.Code.Data.Vec.Base.T_Vec_28
-- Builtin.Binary.BinaryOf.len
d_len_38 :: T_BinaryOf_28 -> Integer
d_len_38 v0
  = case coe v0 of
      C_binary_44 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.Binary.BinaryOf.bits
d_bits_40 :: T_BinaryOf_28 -> MAlonzo.Code.Data.Vec.Base.T_Vec_28
d_bits_40 v0
  = case coe v0 of
      C_binary_44 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.Binary.Byte
d_Byte_46 = ()
type T_Byte_46 = Byte
pattern C_byte_80 a0 a1 a2 a3 a4 a5 a6 a7 = Byte a0 a1 a2 a3 a4 a5 a6 a7
check_byte_80 ::
  Bool ->
  Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> T_Byte_46
check_byte_80 = Byte
cover_Byte_46 :: Byte -> ()
cover_Byte_46 x
  = case x of
      Byte _ _ _ _ _ _ _ _ -> ()
-- Builtin.Binary.Byte.b₁
d_b'8321'_64 :: T_Byte_46 -> Bool
d_b'8321'_64 v0
  = case coe v0 of
      C_byte_80 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.Binary.Byte.b₂
d_b'8322'_66 :: T_Byte_46 -> Bool
d_b'8322'_66 v0
  = case coe v0 of
      C_byte_80 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.Binary.Byte.b₃
d_b'8323'_68 :: T_Byte_46 -> Bool
d_b'8323'_68 v0
  = case coe v0 of
      C_byte_80 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.Binary.Byte.b₄
d_b'8324'_70 :: T_Byte_46 -> Bool
d_b'8324'_70 v0
  = case coe v0 of
      C_byte_80 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.Binary.Byte.b₅
d_b'8325'_72 :: T_Byte_46 -> Bool
d_b'8325'_72 v0
  = case coe v0 of
      C_byte_80 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.Binary.Byte.b₆
d_b'8326'_74 :: T_Byte_46 -> Bool
d_b'8326'_74 v0
  = case coe v0 of
      C_byte_80 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.Binary.Byte.b₇
d_b'8327'_76 :: T_Byte_46 -> Bool
d_b'8327'_76 v0
  = case coe v0 of
      C_byte_80 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.Binary.Byte.b₈
d_b'8328'_78 :: T_Byte_46 -> Bool
d_b'8328'_78 v0
  = case coe v0 of
      C_byte_80 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.Binary.bitsToByte
d_bitsToByte_82 :: MAlonzo.Code.Data.Vec.Base.T_Vec_28 -> T_Byte_46
d_bitsToByte_82 v0
  = case coe v0 of
      MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v2 v3
        -> case coe v3 of
             MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v5 v6
               -> case coe v6 of
                    MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v8 v9
                      -> case coe v9 of
                           MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v11 v12
                             -> case coe v12 of
                                  MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v14 v15
                                    -> case coe v15 of
                                         MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v17 v18
                                           -> case coe v18 of
                                                MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v20 v21
                                                  -> case coe v21 of
                                                       MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v23 v24
                                                         -> coe
                                                              seq (coe v24)
                                                              (coe
                                                                 C_byte_80 (coe v2) (coe v5)
                                                                 (coe v8) (coe v11) (coe v14)
                                                                 (coe v17) (coe v20) (coe v23))
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.Binary.byteToBits
d_byteToBits_100 ::
  T_Byte_46 -> MAlonzo.Code.Data.Vec.Base.T_Vec_28
d_byteToBits_100 v0
  = case coe v0 of
      C_byte_80 v1 v2 v3 v4 v5 v6 v7 v8
        -> coe
             MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v1
             (coe
                MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v2
                (coe
                   MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v3
                   (coe
                      MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v4
                      (coe
                         MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v5
                         (coe
                            MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v6
                            (coe
                               MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v7
                               (coe
                                  MAlonzo.Code.Data.Vec.Base.C__'8759'__38 v8
                                  (coe MAlonzo.Code.Data.Vec.Base.C_'91''93'_32))))))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.Binary.natToByte
d_natToByte_120 ::
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22 -> T_Byte_46
d_natToByte_120 v0 ~v1 = du_natToByte_120 v0
du_natToByte_120 :: Integer -> T_Byte_46
du_natToByte_120 v0
  = coe
      d_bitsToByte_82 (coe d_natToBits_20 (coe (8 :: Integer)) (coe v0))
-- Builtin.Binary.byteToNat
d_byteToNat_124 :: T_Byte_46 -> Integer
d_byteToNat_124 v0
  = coe du_bitsToNat_12 (coe d_byteToBits_100 (coe v0))
-- Builtin.Binary.fillByte
d_fillByte_126 :: Bool -> T_Byte_46
d_fillByte_126 v0
  = coe
      C_byte_80 (coe v0) (coe v0) (coe v0) (coe v0) (coe v0) (coe v0)
      (coe v0) (coe v0)
-- Builtin.Binary.mapByte
d_mapByte_130 :: (Bool -> Bool) -> T_Byte_46 -> T_Byte_46
d_mapByte_130 v0 v1
  = case coe v1 of
      C_byte_80 v2 v3 v4 v5 v6 v7 v8 v9
        -> coe
             C_byte_80 (coe v0 v2) (coe v0 v3) (coe v0 v4) (coe v0 v5)
             (coe v0 v6) (coe v0 v7) (coe v0 v8) (coe v0 v9)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.Binary.zipWithByte
d_zipWithByte_150 ::
  (Bool -> Bool -> Bool) -> T_Byte_46 -> T_Byte_46 -> T_Byte_46
d_zipWithByte_150 v0 v1 v2
  = case coe v1 of
      C_byte_80 v3 v4 v5 v6 v7 v8 v9 v10
        -> case coe v2 of
             C_byte_80 v11 v12 v13 v14 v15 v16 v17 v18
               -> coe
                    C_byte_80 (coe v0 v3 v11) (coe v0 v4 v12) (coe v0 v5 v13)
                    (coe v0 v6 v14) (coe v0 v7 v15) (coe v0 v8 v16) (coe v0 v9 v17)
                    (coe v0 v10 v18)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.Binary._≟_
d__'8799'__190 ::
  T_Byte_46 ->
  T_Byte_46 -> MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d__'8799'__190 v0 v1
  = case coe v0 of
      C_byte_80 v2 v3 v4 v5 v6 v7 v8 v9
        -> case coe v1 of
             C_byte_80 v10 v11 v12 v13 v14 v15 v16 v17
               -> coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
                    erased
                    (coe
                       (\ v18 ->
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
                                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                           (coe
                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                              erased))))))))
                    (coe
                       MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
                       (coe
                          MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196 (coe v2)
                          (coe v10))
                       (coe
                          MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
                          (coe
                             MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196 (coe v3)
                             (coe v11))
                          (coe
                             MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
                             (coe
                                MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196 (coe v4)
                                (coe v12))
                             (coe
                                MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
                                (coe
                                   MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196 (coe v5)
                                   (coe v13))
                                (coe
                                   MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
                                   (coe
                                      MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196 (coe v6)
                                      (coe v14))
                                   (coe
                                      MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
                                      (coe
                                         MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196 (coe v7)
                                         (coe v15))
                                      (coe
                                         MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
                                         (coe
                                            MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                                            (coe v8) (coe v16))
                                         (coe
                                            MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                                            (coe v9) (coe v17)))))))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.Binary.bitVal-%2
d_bitVal'45''37'2_230 ::
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_bitVal'45''37'2_230 = erased
-- Builtin.Binary.bitsToByte-byteToBits
d_bitsToByte'45'byteToBits_246 ::
  T_Byte_46 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_bitsToByte'45'byteToBits_246 = erased
-- Builtin.Binary.byteToBits-bitsToByte
d_byteToBits'45'bitsToByte_250 ::
  MAlonzo.Code.Data.Vec.Base.T_Vec_28 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_byteToBits'45'bitsToByte_250 = erased
-- Builtin.Binary.bitsToNat-natToBits
d_bitsToNat'45'natToBits_256 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_bitsToNat'45'natToBits_256 = erased
-- Builtin.Binary.parity
d_parity_286 ::
  Bool -> Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_parity_286 = erased
-- Builtin.Binary.half
d_half_304 ::
  Bool -> Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_half_304 = erased
-- Builtin.Binary._.1%2+x*2%2<2
d_1'37'2'43'x'42'2'37'2'60'2_316 ::
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_1'37'2'43'x'42'2'37'2'60'2_316 ~v0
  = du_1'37'2'43'x'42'2'37'2'60'2_316
du_1'37'2'43'x'42'2'37'2'60'2_316 ::
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_1'37'2'43'x'42'2'37'2'60'2_316
  = coe
      MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
      (coe
         MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
         (coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26))
-- Builtin.Binary.natToBits-bitsToNat
d_natToBits'45'bitsToNat_328 ::
  Integer ->
  MAlonzo.Code.Data.Vec.Base.T_Vec_28 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_natToBits'45'bitsToNat_328 = erased
-- Builtin.Binary._.x
d_x_340 ::
  Integer -> Bool -> MAlonzo.Code.Data.Vec.Base.T_Vec_28 -> Integer
d_x_340 ~v0 ~v1 v2 = du_x_340 v2
du_x_340 :: MAlonzo.Code.Data.Vec.Base.T_Vec_28 -> Integer
du_x_340 v0 = coe du_bitsToNat_12 (coe v0)
-- Builtin.Binary.natToBits-injective
d_natToBits'45'injective_348 ::
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_natToBits'45'injective_348 = erased
-- Builtin.Binary.byteToNat-injective
d_byteToNat'45'injective_366 ::
  T_Byte_46 ->
  T_Byte_46 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_byteToNat'45'injective_366 = erased
-- Builtin.Binary.bits-canonical
d_bits'45'canonical_378 ::
  Integer ->
  T_BinaryOf_28 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_bits'45'canonical_378 = erased
-- Builtin.Binary.bitLengthAcc
d_bitLengthAcc_388 :: Integer -> Integer -> Integer
d_bitLengthAcc_388 v0 v1
  = let v2 = 1 :: Integer in
    coe
      (case coe v0 of
         _ | coe geqInt (coe v0) (coe (1 :: Integer)) ->
             let v3 = subInt (coe v0) (coe (1 :: Integer)) in
             coe
               (case coe v1 of
                  _ | coe geqInt (coe v1) (coe (2 :: Integer)) ->
                      coe
                        addInt (coe (1 :: Integer))
                        (coe
                           d_bitLengthAcc_388 (coe v3)
                           (coe
                              MAlonzo.Code.Data.Nat.Base.du__'47'__318 (coe v1)
                              (coe (2 :: Integer))))
                  1 -> coe v2
                  _ -> coe v2)
         _ -> coe v2)
-- Builtin.Binary.bitLength
d_bitLength_394 :: Integer -> Integer
d_bitLength_394 v0 = coe d_bitLengthAcc_388 (coe v0) (coe v0)
-- Builtin.Binary.n<2*[1+n/2]
d_n'60'2'42''91'1'43'n'47'2'93'_400 ::
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_n'60'2'42''91'1'43'n'47'2'93'_400 v0
  = coe
      MAlonzo.Code.Relation.Binary.Reasoning.Syntax.du_begin__128
      (coe
         MAlonzo.Code.Relation.Binary.Reasoning.Base.Triple.du_strictRelation_202)
      (coe v0)
      (coe
         mulInt (coe (2 :: Integer))
         (coe
            addInt (coe (1 :: Integer))
            (coe
               MAlonzo.Code.Data.Nat.Base.du__'47'__318 (coe v0)
               (coe (2 :: Integer)))))
      (coe
         MAlonzo.Code.Relation.Binary.Reasoning.Syntax.du_step'45''8801''45''10217'_438
         (\ v1 v2 v3 v4 v5 -> v5) v0
         (addInt
            (coe
               MAlonzo.Code.Data.Nat.Base.du__'37'__330 (coe v0)
               (coe (2 :: Integer)))
            (coe
               mulInt
               (coe
                  MAlonzo.Code.Data.Nat.Base.du__'47'__318 (coe v0)
                  (coe (2 :: Integer)))
               (coe (2 :: Integer))))
         (mulInt
            (coe (2 :: Integer))
            (coe
               addInt (coe (1 :: Integer))
               (coe
                  MAlonzo.Code.Data.Nat.Base.du__'47'__318 (coe v0)
                  (coe (2 :: Integer)))))
         (coe
            MAlonzo.Code.Relation.Binary.Reasoning.Syntax.du_step'45''60'_314
            (coe
               MAlonzo.Code.Relation.Binary.Reasoning.Base.Triple.du_'60''45'go_152
               (\ v1 v2 v3 v4 v5 ->
                  coe
                    MAlonzo.Code.Data.Nat.Properties.du_'60''45'trans_3122 v2 v4 v5)
               (coe
                  MAlonzo.Code.Relation.Binary.PropositionalEquality.Core.du_resp'8322'_160)
               (\ v1 v2 v3 v4 v5 ->
                  coe
                    MAlonzo.Code.Data.Nat.Properties.du_'60''45''8804''45'trans_3134 v4
                    v5))
            (addInt
               (coe
                  MAlonzo.Code.Data.Nat.Base.du__'37'__330 (coe v0)
                  (coe (2 :: Integer)))
               (coe
                  mulInt
                  (coe
                     MAlonzo.Code.Data.Nat.Base.du__'47'__318 (coe v0)
                     (coe (2 :: Integer)))
                  (coe (2 :: Integer))))
            (mulInt
               (coe
                  addInt (coe (1 :: Integer))
                  (coe
                     MAlonzo.Code.Data.Nat.Base.du__'47'__318 (coe v0)
                     (coe (2 :: Integer))))
               (coe (2 :: Integer)))
            (mulInt
               (coe (2 :: Integer))
               (coe
                  addInt (coe (1 :: Integer))
                  (coe
                     MAlonzo.Code.Data.Nat.Base.du__'47'__318 (coe v0)
                     (coe (2 :: Integer)))))
            (coe
               MAlonzo.Code.Relation.Binary.Reasoning.Syntax.du_step'45''8801''45''10217'_438
               (\ v1 v2 v3 v4 v5 -> v5)
               (mulInt
                  (coe
                     addInt (coe (1 :: Integer))
                     (coe
                        MAlonzo.Code.Data.Nat.Base.du__'47'__318 (coe v0)
                        (coe (2 :: Integer))))
                  (coe (2 :: Integer)))
               (mulInt
                  (coe (2 :: Integer))
                  (coe
                     addInt (coe (1 :: Integer))
                     (coe
                        MAlonzo.Code.Data.Nat.Base.du__'47'__318 (coe v0)
                        (coe (2 :: Integer)))))
               (mulInt
                  (coe (2 :: Integer))
                  (coe
                     addInt (coe (1 :: Integer))
                     (coe
                        MAlonzo.Code.Data.Nat.Base.du__'47'__318 (coe v0)
                        (coe (2 :: Integer)))))
               (coe
                  MAlonzo.Code.Relation.Binary.Reasoning.Syntax.du__'8718'_494
                  (coe
                     MAlonzo.Code.Relation.Binary.Reasoning.Base.Triple.du_stop_166
                     (coe MAlonzo.Code.Data.Nat.Properties.d_'8804''45'isPreorder_2950))
                  (coe
                     mulInt (coe (2 :: Integer))
                     (coe
                        addInt (coe (1 :: Integer))
                        (coe
                           MAlonzo.Code.Data.Nat.Base.du__'47'__318 (coe v0)
                           (coe (2 :: Integer))))))
               erased)
            (coe
               MAlonzo.Code.Data.Nat.Properties.d_'43''45'mono'737''45''60'_3710
               (mulInt
                  (coe
                     MAlonzo.Code.Data.Nat.Base.du__'47'__318 (coe v0)
                     (coe (2 :: Integer)))
                  (coe (2 :: Integer)))
               (remInt (coe v0) (coe (2 :: Integer))) (2 :: Integer)
               (coe
                  MAlonzo.Code.Data.Nat.DivMod.du_m'37'n'60'n_166 (coe v0)
                  (coe (2 :: Integer)))))
         erased)
-- Builtin.Binary.n<2^bitLengthAcc
d_n'60'2'94'bitLengthAcc_412 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_n'60'2'94'bitLengthAcc_412 v0 v1 ~v2
  = du_n'60'2'94'bitLengthAcc_412 v0 v1
du_n'60'2'94'bitLengthAcc_412 ::
  Integer -> Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_n'60'2'94'bitLengthAcc_412 v0 v1
  = case coe v0 of
      0 -> coe
             MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
             (coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26)
      _ -> let v2 = subInt (coe v0) (coe (1 :: Integer)) in
           coe
             (case coe v1 of
                0 -> coe
                       MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
                       (coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26)
                1 -> coe
                       MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
                       (coe
                          MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
                          (coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26))
                _ -> coe
                       MAlonzo.Code.Data.Nat.Properties.du_'60''45''8804''45'trans_3134
                       (coe d_n'60'2'42''91'1'43'n'47'2'93'_400 (coe v1))
                       (coe
                          MAlonzo.Code.Data.Nat.Properties.d_'42''45'mono'691''45''8804'_4224
                          (2 :: Integer)
                          (addInt
                             (coe (1 :: Integer))
                             (coe
                                MAlonzo.Code.Data.Nat.Base.du__'47'__318 (coe v1)
                                (coe (2 :: Integer))))
                          (MAlonzo.Code.Data.Nat.Base.d__'94'__276
                             (coe (2 :: Integer))
                             (coe
                                d_bitLengthAcc_388 (coe v2)
                                (coe
                                   MAlonzo.Code.Data.Nat.Base.du__'47'__318 (coe v1)
                                   (coe (2 :: Integer)))))
                          (coe
                             du_n'60'2'94'bitLengthAcc_412 (coe v2)
                             (coe
                                MAlonzo.Code.Data.Nat.Base.du__'47'__318 (coe v1)
                                (coe (2 :: Integer))))))
-- Builtin.Binary._.n/2≤fuel
d_n'47'2'8804'fuel_424 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_n'47'2'8804'fuel_424 ~v0 v1 v2 = du_n'47'2'8804'fuel_424 v1 v2
du_n'47'2'8804'fuel_424 ::
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_n'47'2'8804'fuel_424 v0 v1
  = coe
      MAlonzo.Code.Data.Nat.Base.du_s'8804's'8315''185'_62
      (coe
         MAlonzo.Code.Data.Nat.Properties.du_'60''45''8804''45'trans_3134
         (coe
            MAlonzo.Code.Data.Nat.DivMod.du_m'47'n'60'm_466
            (coe addInt (coe (2 :: Integer)) (coe v0)) (coe (2 :: Integer)))
         (coe v1))
-- Builtin.Binary.n<2^bitLength
d_n'60'2'94'bitLength_428 ::
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_n'60'2'94'bitLength_428 v0
  = coe du_n'60'2'94'bitLengthAcc_412 (coe v0) (coe v0)
-- Builtin.Binary.binaryOfLen
d_binaryOfLen_436 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 -> T_BinaryOf_28
d_binaryOfLen_436 v0 v1 ~v2 = du_binaryOfLen_436 v0 v1
du_binaryOfLen_436 :: Integer -> Integer -> T_BinaryOf_28
du_binaryOfLen_436 v0 v1
  = coe C_binary_44 v0 (d_natToBits_20 (coe v0) (coe v1))
-- Builtin.Binary.binaryOf
d_binaryOf_446 :: Integer -> T_BinaryOf_28
d_binaryOf_446 v0
  = coe du_binaryOfLen_436 (coe d_bitLength_394 (coe v0)) (coe v0)
