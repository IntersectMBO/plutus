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

module MAlonzo.Code.Builtin.ByteString.Order where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Builtin.Binary
import qualified MAlonzo.Code.Builtin.ByteString.Base
import qualified MAlonzo.Code.Data.Bool.Properties
import qualified MAlonzo.Code.Data.Empty
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Data.Vec.Base
import qualified MAlonzo.Code.Relation.Binary.Construct.StrictToNonStrict
import qualified MAlonzo.Code.Relation.Binary.Definitions
import qualified MAlonzo.Code.Relation.Binary.PropositionalEquality.Core
import qualified MAlonzo.Code.Relation.Binary.PropositionalEquality.Properties
import qualified MAlonzo.Code.Relation.Binary.Structures
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core
import qualified MAlonzo.Code.Relation.Nullary.Reflects

-- Builtin.ByteString.Order.Byte._<_
d__'60'__12 a0 a1 = ()
newtype T__'60'__12
  = C_mk'60'_22 MAlonzo.Code.Data.Nat.Base.T__'8804'__22
-- Builtin.ByteString.Order.Byte._<_.<ℕ
d_'60'ℕ_20 ::
  T__'60'__12 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_'60'ℕ_20 v0
  = case coe v0 of
      C_mk'60'_22 v1 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.ByteString.Order.Byte.<-irrefl
d_'60''45'irrefl_24 ::
  MAlonzo.Code.Builtin.Binary.T_Byte_46 ->
  MAlonzo.Code.Builtin.Binary.T_Byte_46 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T__'60'__12 -> MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_'60''45'irrefl_24 = erased
-- Builtin.ByteString.Order.Byte.<-trans
d_'60''45'trans_28 ::
  MAlonzo.Code.Builtin.Binary.T_Byte_46 ->
  MAlonzo.Code.Builtin.Binary.T_Byte_46 ->
  MAlonzo.Code.Builtin.Binary.T_Byte_46 ->
  T__'60'__12 -> T__'60'__12 -> T__'60'__12
d_'60''45'trans_28 ~v0 v1 ~v2 v3 v4 = du_'60''45'trans_28 v1 v3 v4
du_'60''45'trans_28 ::
  MAlonzo.Code.Builtin.Binary.T_Byte_46 ->
  T__'60'__12 -> T__'60'__12 -> T__'60'__12
du_'60''45'trans_28 v0 v1 v2
  = case coe v1 of
      C_mk'60'_22 v3
        -> case coe v2 of
             C_mk'60'_22 v4
               -> coe
                    C_mk'60'_22
                    (coe
                       MAlonzo.Code.Data.Nat.Properties.du_'60''45'trans_3122
                       (coe MAlonzo.Code.Builtin.Binary.d_byteToNat_124 (coe v0)) (coe v3)
                       (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.ByteString.Order.Byte.<-cmp
d_'60''45'cmp_34 ::
  MAlonzo.Code.Builtin.Binary.T_Byte_46 ->
  MAlonzo.Code.Builtin.Binary.T_Byte_46 ->
  MAlonzo.Code.Relation.Binary.Definitions.T_Tri_158
d_'60''45'cmp_34 v0 v1
  = let v2
          = coe
              MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
              erased
              (coe
                 (\ v2 ->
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
                    MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                    (coe MAlonzo.Code.Builtin.Binary.d_b'8321'_64 (coe v0))
                    (coe MAlonzo.Code.Builtin.Binary.d_b'8321'_64 (coe v1)))
                 (coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
                    (coe
                       MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                       (coe MAlonzo.Code.Builtin.Binary.d_b'8322'_66 (coe v0))
                       (coe MAlonzo.Code.Builtin.Binary.d_b'8322'_66 (coe v1)))
                    (coe
                       MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
                       (coe
                          MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                          (coe MAlonzo.Code.Builtin.Binary.d_b'8323'_68 (coe v0))
                          (coe MAlonzo.Code.Builtin.Binary.d_b'8323'_68 (coe v1)))
                       (coe
                          MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
                          (coe
                             MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                             (coe MAlonzo.Code.Builtin.Binary.d_b'8324'_70 (coe v0))
                             (coe MAlonzo.Code.Builtin.Binary.d_b'8324'_70 (coe v1)))
                          (coe
                             MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
                             (coe
                                MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                                (coe MAlonzo.Code.Builtin.Binary.d_b'8325'_72 (coe v0))
                                (coe MAlonzo.Code.Builtin.Binary.d_b'8325'_72 (coe v1)))
                             (coe
                                MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
                                (coe
                                   MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                                   (coe MAlonzo.Code.Builtin.Binary.d_b'8326'_74 (coe v0))
                                   (coe MAlonzo.Code.Builtin.Binary.d_b'8326'_74 (coe v1)))
                                (coe
                                   MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
                                   (coe
                                      MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                                      (coe MAlonzo.Code.Builtin.Binary.d_b'8327'_76 (coe v0))
                                      (coe MAlonzo.Code.Builtin.Binary.d_b'8327'_76 (coe v1)))
                                   (coe
                                      MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                                      (coe MAlonzo.Code.Builtin.Binary.d_b'8328'_78 (coe v0))
                                      (coe
                                         MAlonzo.Code.Builtin.Binary.d_b'8328'_78
                                         (coe v1)))))))))) in
    coe
      (case coe v2 of
         MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v3 v4
           -> if coe v3
                then coe
                       seq (coe v4)
                       (coe
                          MAlonzo.Code.Relation.Binary.Definitions.C_tri'8776'_180 erased)
                else (case coe v4 of
                        MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26
                          -> let v6
                                   = addInt
                                       (coe
                                          MAlonzo.Code.Builtin.Binary.d_bitVal_8
                                          (coe MAlonzo.Code.Builtin.Binary.d_b'8321'_64 (coe v0)))
                                       (coe
                                          mulInt (coe (2 :: Integer))
                                          (coe
                                             MAlonzo.Code.Builtin.Binary.du_bitsToNat_12
                                             (coe
                                                MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                (MAlonzo.Code.Builtin.Binary.d_b'8322'_66 (coe v0))
                                                (coe
                                                   MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                   (MAlonzo.Code.Builtin.Binary.d_b'8323'_68
                                                      (coe v0))
                                                   (coe
                                                      MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                      (MAlonzo.Code.Builtin.Binary.d_b'8324'_70
                                                         (coe v0))
                                                      (coe
                                                         MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                         (MAlonzo.Code.Builtin.Binary.d_b'8325'_72
                                                            (coe v0))
                                                         (coe
                                                            MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                            (MAlonzo.Code.Builtin.Binary.d_b'8326'_74
                                                               (coe v0))
                                                            (coe
                                                               MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                               (MAlonzo.Code.Builtin.Binary.d_b'8327'_76
                                                                  (coe v0))
                                                               (coe
                                                                  MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                  (MAlonzo.Code.Builtin.Binary.d_b'8328'_78
                                                                     (coe v0))
                                                                  (coe
                                                                     MAlonzo.Code.Data.Vec.Base.C_'91''93'_32)))))))))) in
                             coe
                               (let v7 = MAlonzo.Code.Builtin.Binary.d_byteToNat_124 (coe v1) in
                                coe
                                  (let v8
                                         = coe
                                             MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
                                             erased
                                             (\ v8 ->
                                                coe
                                                  MAlonzo.Code.Data.Nat.Properties.du_'8801''8658''8801''7495'_2786
                                                  (coe
                                                     addInt
                                                     (coe
                                                        MAlonzo.Code.Builtin.Binary.d_bitVal_8
                                                        (coe
                                                           MAlonzo.Code.Builtin.Binary.d_b'8321'_64
                                                           (coe v0)))
                                                     (coe
                                                        mulInt (coe (2 :: Integer))
                                                        (coe
                                                           MAlonzo.Code.Builtin.Binary.du_bitsToNat_12
                                                           (coe
                                                              MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                              (MAlonzo.Code.Builtin.Binary.d_b'8322'_66
                                                                 (coe v0))
                                                              (coe
                                                                 MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                 (MAlonzo.Code.Builtin.Binary.d_b'8323'_68
                                                                    (coe v0))
                                                                 (coe
                                                                    MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                    (MAlonzo.Code.Builtin.Binary.d_b'8324'_70
                                                                       (coe v0))
                                                                    (coe
                                                                       MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                       (MAlonzo.Code.Builtin.Binary.d_b'8325'_72
                                                                          (coe v0))
                                                                       (coe
                                                                          MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                          (MAlonzo.Code.Builtin.Binary.d_b'8326'_74
                                                                             (coe v0))
                                                                          (coe
                                                                             MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                             (MAlonzo.Code.Builtin.Binary.d_b'8327'_76
                                                                                (coe v0))
                                                                             (coe
                                                                                MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                (MAlonzo.Code.Builtin.Binary.d_b'8328'_78
                                                                                   (coe v0))
                                                                                (coe
                                                                                   MAlonzo.Code.Data.Vec.Base.C_'91''93'_32))))))))))))
                                             (coe
                                                MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                                                (coe
                                                   eqInt
                                                   (coe
                                                      addInt
                                                      (coe
                                                         MAlonzo.Code.Builtin.Binary.d_bitVal_8
                                                         (coe
                                                            MAlonzo.Code.Builtin.Binary.d_b'8321'_64
                                                            (coe v0)))
                                                      (coe
                                                         mulInt (coe (2 :: Integer))
                                                         (coe
                                                            MAlonzo.Code.Builtin.Binary.du_bitsToNat_12
                                                            (coe
                                                               MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                               (MAlonzo.Code.Builtin.Binary.d_b'8322'_66
                                                                  (coe v0))
                                                               (coe
                                                                  MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                  (MAlonzo.Code.Builtin.Binary.d_b'8323'_68
                                                                     (coe v0))
                                                                  (coe
                                                                     MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                     (MAlonzo.Code.Builtin.Binary.d_b'8324'_70
                                                                        (coe v0))
                                                                     (coe
                                                                        MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                        (MAlonzo.Code.Builtin.Binary.d_b'8325'_72
                                                                           (coe v0))
                                                                        (coe
                                                                           MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                           (MAlonzo.Code.Builtin.Binary.d_b'8326'_74
                                                                              (coe v0))
                                                                           (coe
                                                                              MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                              (MAlonzo.Code.Builtin.Binary.d_b'8327'_76
                                                                                 (coe v0))
                                                                              (coe
                                                                                 MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                 (MAlonzo.Code.Builtin.Binary.d_b'8328'_78
                                                                                    (coe v0))
                                                                                 (coe
                                                                                    MAlonzo.Code.Data.Vec.Base.C_'91''93'_32)))))))))))
                                                   (coe
                                                      MAlonzo.Code.Builtin.Binary.d_byteToNat_124
                                                      (coe v1)))
                                                (coe
                                                   MAlonzo.Code.Relation.Nullary.Reflects.d_T'45'reflects_70
                                                   (coe
                                                      eqInt
                                                      (coe
                                                         addInt
                                                         (coe
                                                            MAlonzo.Code.Builtin.Binary.d_bitVal_8
                                                            (coe
                                                               MAlonzo.Code.Builtin.Binary.d_b'8321'_64
                                                               (coe v0)))
                                                         (coe
                                                            mulInt (coe (2 :: Integer))
                                                            (coe
                                                               MAlonzo.Code.Builtin.Binary.du_bitsToNat_12
                                                               (coe
                                                                  MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                  (MAlonzo.Code.Builtin.Binary.d_b'8322'_66
                                                                     (coe v0))
                                                                  (coe
                                                                     MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                     (MAlonzo.Code.Builtin.Binary.d_b'8323'_68
                                                                        (coe v0))
                                                                     (coe
                                                                        MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                        (MAlonzo.Code.Builtin.Binary.d_b'8324'_70
                                                                           (coe v0))
                                                                        (coe
                                                                           MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                           (MAlonzo.Code.Builtin.Binary.d_b'8325'_72
                                                                              (coe v0))
                                                                           (coe
                                                                              MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                              (MAlonzo.Code.Builtin.Binary.d_b'8326'_74
                                                                                 (coe v0))
                                                                              (coe
                                                                                 MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                 (MAlonzo.Code.Builtin.Binary.d_b'8327'_76
                                                                                    (coe v0))
                                                                                 (coe
                                                                                    MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                    (MAlonzo.Code.Builtin.Binary.d_b'8328'_78
                                                                                       (coe v0))
                                                                                    (coe
                                                                                       MAlonzo.Code.Data.Vec.Base.C_'91''93'_32)))))))))))
                                                      (coe
                                                         MAlonzo.Code.Builtin.Binary.d_byteToNat_124
                                                         (coe v1))))) in
                                   coe
                                     (case coe v8 of
                                        MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v9 v10
                                          -> if coe v9
                                               then coe
                                                      seq (coe v10)
                                                      (coe
                                                         MAlonzo.Code.Data.Empty.du_'8869''45'elim_12)
                                               else (let v11
                                                           = seq
                                                               (coe v10)
                                                               (let v11
                                                                      = ltInt
                                                                          (coe
                                                                             addInt
                                                                             (coe
                                                                                MAlonzo.Code.Builtin.Binary.d_bitVal_8
                                                                                (coe
                                                                                   MAlonzo.Code.Builtin.Binary.d_b'8321'_64
                                                                                   (coe v0)))
                                                                             (coe
                                                                                mulInt
                                                                                (coe (2 :: Integer))
                                                                                (coe
                                                                                   MAlonzo.Code.Builtin.Binary.du_bitsToNat_12
                                                                                   (coe
                                                                                      MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                      (MAlonzo.Code.Builtin.Binary.d_b'8322'_66
                                                                                         (coe v0))
                                                                                      (coe
                                                                                         MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                         (MAlonzo.Code.Builtin.Binary.d_b'8323'_68
                                                                                            (coe
                                                                                               v0))
                                                                                         (coe
                                                                                            MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                            (MAlonzo.Code.Builtin.Binary.d_b'8324'_70
                                                                                               (coe
                                                                                                  v0))
                                                                                            (coe
                                                                                               MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                               (MAlonzo.Code.Builtin.Binary.d_b'8325'_72
                                                                                                  (coe
                                                                                                     v0))
                                                                                               (coe
                                                                                                  MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                                  (MAlonzo.Code.Builtin.Binary.d_b'8326'_74
                                                                                                     (coe
                                                                                                        v0))
                                                                                                  (coe
                                                                                                     MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                                     (MAlonzo.Code.Builtin.Binary.d_b'8327'_76
                                                                                                        (coe
                                                                                                           v0))
                                                                                                     (coe
                                                                                                        MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                                        (MAlonzo.Code.Builtin.Binary.d_b'8328'_78
                                                                                                           (coe
                                                                                                              v0))
                                                                                                        (coe
                                                                                                           MAlonzo.Code.Data.Vec.Base.C_'91''93'_32)))))))))))
                                                                          (coe
                                                                             MAlonzo.Code.Builtin.Binary.d_byteToNat_124
                                                                             (coe v1)) in
                                                                coe
                                                                  (if coe v11
                                                                     then coe
                                                                            seq
                                                                            (coe
                                                                               MAlonzo.Code.Relation.Nullary.Reflects.d_T'45'reflects_70
                                                                               (coe v11))
                                                                            (coe
                                                                               MAlonzo.Code.Relation.Binary.Definitions.C_tri'60'_172
                                                                               (coe
                                                                                  MAlonzo.Code.Data.Nat.Properties.du_'60''7495''8658''60'_2824
                                                                                  (coe v6)))
                                                                     else coe
                                                                            seq
                                                                            (coe
                                                                               MAlonzo.Code.Relation.Nullary.Reflects.d_T'45'reflects_70
                                                                               (coe v11))
                                                                            (coe
                                                                               MAlonzo.Code.Relation.Binary.Definitions.C_tri'62'_188
                                                                               (coe
                                                                                  MAlonzo.Code.Data.Nat.Properties.du_'8804''8743''8802''8658''60'_3060
                                                                                  (coe v6)
                                                                                  (coe
                                                                                     MAlonzo.Code.Data.Nat.Properties.du_'8814''8658''8805'_3044
                                                                                     (coe v6)
                                                                                     (coe
                                                                                        v7)))))) in
                                                     coe
                                                       (case coe v11 of
                                                          MAlonzo.Code.Relation.Binary.Definitions.C_tri'60'_172 v12
                                                            -> coe
                                                                 MAlonzo.Code.Relation.Binary.Definitions.C_tri'60'_172
                                                                 (coe C_mk'60'_22 (coe v12))
                                                          MAlonzo.Code.Relation.Binary.Definitions.C_tri'8776'_180 v13
                                                            -> coe
                                                                 MAlonzo.Code.Data.Empty.du_'8869''45'elim_12
                                                          MAlonzo.Code.Relation.Binary.Definitions.C_tri'62'_188 v14
                                                            -> coe
                                                                 MAlonzo.Code.Relation.Binary.Definitions.C_tri'62'_188
                                                                 (coe C_mk'60'_22 (coe v14))
                                                          _ -> MAlonzo.RTE.mazUnreachableError))
                                        _ -> MAlonzo.RTE.mazUnreachableError)))
                        _ -> MAlonzo.RTE.mazUnreachableError)
         _ -> MAlonzo.RTE.mazUnreachableError)
-- Builtin.ByteString.Order.Byte.<-isStrictTotalOrder
d_'60''45'isStrictTotalOrder_90 ::
  MAlonzo.Code.Relation.Binary.Structures.T_IsStrictTotalOrder_624
d_'60''45'isStrictTotalOrder_90
  = coe
      MAlonzo.Code.Relation.Binary.Structures.C_constructor_680
      (coe
         MAlonzo.Code.Relation.Binary.Structures.C_constructor_412
         (coe
            MAlonzo.Code.Relation.Binary.PropositionalEquality.Properties.du_isEquivalence_396)
         (\ v0 v1 v2 v3 v4 -> coe du_'60''45'trans_28 v1 v3 v4)
         (coe
            MAlonzo.Code.Relation.Binary.PropositionalEquality.Core.du_resp'8322'_160))
      (coe d_'60''45'cmp_34)
-- Builtin.ByteString.Order._<_
d__'60'__92 a0 a1 = ()
data T__'60'__92
  = C_'91''93''60''8759'_98 | C_head'60'_108 T__'60'__12 |
    C_tail'60'_116 T__'60'__92
-- Builtin.ByteString.Order.<-irrefl
d_'60''45'irrefl_118 ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T__'60'__92 -> MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_'60''45'irrefl_118 = erased
-- Builtin.ByteString.Order.<-trans
d_'60''45'trans_124 ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  T__'60'__92 -> T__'60'__92 -> T__'60'__92
d_'60''45'trans_124 v0 v1 v2 v3 v4
  = case coe v3 of
      C_'91''93''60''8759'_98
        -> coe seq (coe v4) (coe C_'91''93''60''8759'_98)
      C_head'60'_108 v9
        -> case coe v1 of
             MAlonzo.Code.Builtin.ByteString.Base.C__'8759'__10 v10 v11
               -> case coe v4 of
                    C_head'60'_108 v16
                      -> coe
                           C_head'60'_108
                           (coe du_'60''45'trans_28 (coe v10) (coe v9) (coe v16))
                    C_tail'60'_116 v15 -> coe C_head'60'_108 v9
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_tail'60'_116 v8
        -> case coe v0 of
             MAlonzo.Code.Builtin.ByteString.Base.C__'8759'__10 v9 v10
               -> case coe v1 of
                    MAlonzo.Code.Builtin.ByteString.Base.C__'8759'__10 v11 v12
                      -> case coe v4 of
                           C_head'60'_108 v17 -> coe C_head'60'_108 v17
                           C_tail'60'_116 v16
                             -> case coe v2 of
                                  MAlonzo.Code.Builtin.ByteString.Base.C__'8759'__10 v17 v18
                                    -> coe
                                         C_tail'60'_116
                                         (d_'60''45'trans_124
                                            (coe v10) (coe v12) (coe v18) (coe v8) (coe v16))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.ByteString.Order.<-cmp
d_'60''45'cmp_138 ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Relation.Binary.Definitions.T_Tri_158
d_'60''45'cmp_138 v0 v1
  = case coe v0 of
      MAlonzo.Code.Builtin.ByteString.Base.C_'91''93'_8
        -> case coe v1 of
             MAlonzo.Code.Builtin.ByteString.Base.C_'91''93'_8
               -> coe
                    MAlonzo.Code.Relation.Binary.Definitions.C_tri'8776'_180 erased
             MAlonzo.Code.Builtin.ByteString.Base.C__'8759'__10 v2 v3
               -> coe
                    MAlonzo.Code.Relation.Binary.Definitions.C_tri'60'_172
                    (coe C_'91''93''60''8759'_98)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Builtin.ByteString.Base.C__'8759'__10 v2 v3
        -> case coe v1 of
             MAlonzo.Code.Builtin.ByteString.Base.C_'91''93'_8
               -> coe
                    MAlonzo.Code.Relation.Binary.Definitions.C_tri'62'_188
                    (coe C_'91''93''60''8759'_98)
             MAlonzo.Code.Builtin.ByteString.Base.C__'8759'__10 v4 v5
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
                              then let v9
                                         = seq
                                             (coe v8)
                                             (coe
                                                MAlonzo.Code.Relation.Binary.Definitions.C_tri'8776'_180
                                                erased) in
                                   coe
                                     (case coe v9 of
                                        MAlonzo.Code.Relation.Binary.Definitions.C_tri'60'_172 v10
                                          -> coe
                                               MAlonzo.Code.Relation.Binary.Definitions.C_tri'60'_172
                                               (coe C_head'60'_108 v10)
                                        MAlonzo.Code.Relation.Binary.Definitions.C_tri'8776'_180 v11
                                          -> let v13 = d_'60''45'cmp_138 (coe v3) (coe v5) in
                                             coe
                                               (case coe v13 of
                                                  MAlonzo.Code.Relation.Binary.Definitions.C_tri'60'_172 v14
                                                    -> coe
                                                         MAlonzo.Code.Relation.Binary.Definitions.C_tri'60'_172
                                                         (coe C_tail'60'_116 v14)
                                                  MAlonzo.Code.Relation.Binary.Definitions.C_tri'8776'_180 v15
                                                    -> coe
                                                         MAlonzo.Code.Relation.Binary.Definitions.C_tri'8776'_180
                                                         erased
                                                  MAlonzo.Code.Relation.Binary.Definitions.C_tri'62'_188 v16
                                                    -> coe
                                                         MAlonzo.Code.Relation.Binary.Definitions.C_tri'62'_188
                                                         (coe C_tail'60'_116 v16)
                                                  _ -> MAlonzo.RTE.mazUnreachableError)
                                        MAlonzo.Code.Relation.Binary.Definitions.C_tri'62'_188 v12
                                          -> coe
                                               MAlonzo.Code.Relation.Binary.Definitions.C_tri'62'_188
                                               (coe C_head'60'_108 v12)
                                        _ -> MAlonzo.RTE.mazUnreachableError)
                              else (case coe v8 of
                                      MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26
                                        -> let v10
                                                 = addInt
                                                     (coe
                                                        MAlonzo.Code.Builtin.Binary.d_bitVal_8
                                                        (coe
                                                           MAlonzo.Code.Builtin.Binary.d_b'8321'_64
                                                           (coe v2)))
                                                     (coe
                                                        mulInt (coe (2 :: Integer))
                                                        (coe
                                                           MAlonzo.Code.Builtin.Binary.du_bitsToNat_12
                                                           (coe
                                                              MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                              (MAlonzo.Code.Builtin.Binary.d_b'8322'_66
                                                                 (coe v2))
                                                              (coe
                                                                 MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                 (MAlonzo.Code.Builtin.Binary.d_b'8323'_68
                                                                    (coe v2))
                                                                 (coe
                                                                    MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                    (MAlonzo.Code.Builtin.Binary.d_b'8324'_70
                                                                       (coe v2))
                                                                    (coe
                                                                       MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                       (MAlonzo.Code.Builtin.Binary.d_b'8325'_72
                                                                          (coe v2))
                                                                       (coe
                                                                          MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                          (MAlonzo.Code.Builtin.Binary.d_b'8326'_74
                                                                             (coe v2))
                                                                          (coe
                                                                             MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                             (MAlonzo.Code.Builtin.Binary.d_b'8327'_76
                                                                                (coe v2))
                                                                             (coe
                                                                                MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                (MAlonzo.Code.Builtin.Binary.d_b'8328'_78
                                                                                   (coe v2))
                                                                                (coe
                                                                                   MAlonzo.Code.Data.Vec.Base.C_'91''93'_32)))))))))) in
                                           coe
                                             (let v11
                                                    = MAlonzo.Code.Builtin.Binary.d_byteToNat_124
                                                        (coe v4) in
                                              coe
                                                (let v12
                                                       = coe
                                                           MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
                                                           erased
                                                           (\ v12 ->
                                                              coe
                                                                MAlonzo.Code.Data.Nat.Properties.du_'8801''8658''8801''7495'_2786
                                                                (coe
                                                                   addInt
                                                                   (coe
                                                                      MAlonzo.Code.Builtin.Binary.d_bitVal_8
                                                                      (coe
                                                                         MAlonzo.Code.Builtin.Binary.d_b'8321'_64
                                                                         (coe v2)))
                                                                   (coe
                                                                      mulInt (coe (2 :: Integer))
                                                                      (coe
                                                                         MAlonzo.Code.Builtin.Binary.du_bitsToNat_12
                                                                         (coe
                                                                            MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                            (MAlonzo.Code.Builtin.Binary.d_b'8322'_66
                                                                               (coe v2))
                                                                            (coe
                                                                               MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                               (MAlonzo.Code.Builtin.Binary.d_b'8323'_68
                                                                                  (coe v2))
                                                                               (coe
                                                                                  MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                  (MAlonzo.Code.Builtin.Binary.d_b'8324'_70
                                                                                     (coe v2))
                                                                                  (coe
                                                                                     MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                     (MAlonzo.Code.Builtin.Binary.d_b'8325'_72
                                                                                        (coe v2))
                                                                                     (coe
                                                                                        MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                        (MAlonzo.Code.Builtin.Binary.d_b'8326'_74
                                                                                           (coe v2))
                                                                                        (coe
                                                                                           MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                           (MAlonzo.Code.Builtin.Binary.d_b'8327'_76
                                                                                              (coe
                                                                                                 v2))
                                                                                           (coe
                                                                                              MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                              (MAlonzo.Code.Builtin.Binary.d_b'8328'_78
                                                                                                 (coe
                                                                                                    v2))
                                                                                              (coe
                                                                                                 MAlonzo.Code.Data.Vec.Base.C_'91''93'_32))))))))))))
                                                           (coe
                                                              MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                                                              (coe
                                                                 eqInt
                                                                 (coe
                                                                    addInt
                                                                    (coe
                                                                       MAlonzo.Code.Builtin.Binary.d_bitVal_8
                                                                       (coe
                                                                          MAlonzo.Code.Builtin.Binary.d_b'8321'_64
                                                                          (coe v2)))
                                                                    (coe
                                                                       mulInt (coe (2 :: Integer))
                                                                       (coe
                                                                          MAlonzo.Code.Builtin.Binary.du_bitsToNat_12
                                                                          (coe
                                                                             MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                             (MAlonzo.Code.Builtin.Binary.d_b'8322'_66
                                                                                (coe v2))
                                                                             (coe
                                                                                MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                (MAlonzo.Code.Builtin.Binary.d_b'8323'_68
                                                                                   (coe v2))
                                                                                (coe
                                                                                   MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                   (MAlonzo.Code.Builtin.Binary.d_b'8324'_70
                                                                                      (coe v2))
                                                                                   (coe
                                                                                      MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                      (MAlonzo.Code.Builtin.Binary.d_b'8325'_72
                                                                                         (coe v2))
                                                                                      (coe
                                                                                         MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                         (MAlonzo.Code.Builtin.Binary.d_b'8326'_74
                                                                                            (coe
                                                                                               v2))
                                                                                         (coe
                                                                                            MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                            (MAlonzo.Code.Builtin.Binary.d_b'8327'_76
                                                                                               (coe
                                                                                                  v2))
                                                                                            (coe
                                                                                               MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                               (MAlonzo.Code.Builtin.Binary.d_b'8328'_78
                                                                                                  (coe
                                                                                                     v2))
                                                                                               (coe
                                                                                                  MAlonzo.Code.Data.Vec.Base.C_'91''93'_32)))))))))))
                                                                 (coe
                                                                    MAlonzo.Code.Builtin.Binary.d_byteToNat_124
                                                                    (coe v4)))
                                                              (coe
                                                                 MAlonzo.Code.Relation.Nullary.Reflects.d_T'45'reflects_70
                                                                 (coe
                                                                    eqInt
                                                                    (coe
                                                                       addInt
                                                                       (coe
                                                                          MAlonzo.Code.Builtin.Binary.d_bitVal_8
                                                                          (coe
                                                                             MAlonzo.Code.Builtin.Binary.d_b'8321'_64
                                                                             (coe v2)))
                                                                       (coe
                                                                          mulInt
                                                                          (coe (2 :: Integer))
                                                                          (coe
                                                                             MAlonzo.Code.Builtin.Binary.du_bitsToNat_12
                                                                             (coe
                                                                                MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                (MAlonzo.Code.Builtin.Binary.d_b'8322'_66
                                                                                   (coe v2))
                                                                                (coe
                                                                                   MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                   (MAlonzo.Code.Builtin.Binary.d_b'8323'_68
                                                                                      (coe v2))
                                                                                   (coe
                                                                                      MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                      (MAlonzo.Code.Builtin.Binary.d_b'8324'_70
                                                                                         (coe v2))
                                                                                      (coe
                                                                                         MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                         (MAlonzo.Code.Builtin.Binary.d_b'8325'_72
                                                                                            (coe
                                                                                               v2))
                                                                                         (coe
                                                                                            MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                            (MAlonzo.Code.Builtin.Binary.d_b'8326'_74
                                                                                               (coe
                                                                                                  v2))
                                                                                            (coe
                                                                                               MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                               (MAlonzo.Code.Builtin.Binary.d_b'8327'_76
                                                                                                  (coe
                                                                                                     v2))
                                                                                               (coe
                                                                                                  MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                                  (MAlonzo.Code.Builtin.Binary.d_b'8328'_78
                                                                                                     (coe
                                                                                                        v2))
                                                                                                  (coe
                                                                                                     MAlonzo.Code.Data.Vec.Base.C_'91''93'_32)))))))))))
                                                                    (coe
                                                                       MAlonzo.Code.Builtin.Binary.d_byteToNat_124
                                                                       (coe v4))))) in
                                                 coe
                                                   (case coe v12 of
                                                      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v13 v14
                                                        -> if coe v13
                                                             then let v15
                                                                        = seq
                                                                            (coe v14)
                                                                            (coe
                                                                               MAlonzo.Code.Data.Empty.du_'8869''45'elim_12) in
                                                                  coe
                                                                    (case coe v15 of
                                                                       MAlonzo.Code.Relation.Binary.Definitions.C_tri'60'_172 v16
                                                                         -> coe
                                                                              MAlonzo.Code.Relation.Binary.Definitions.C_tri'60'_172
                                                                              (coe
                                                                                 C_head'60'_108 v16)
                                                                       MAlonzo.Code.Relation.Binary.Definitions.C_tri'8776'_180 v17
                                                                         -> let v19
                                                                                  = d_'60''45'cmp_138
                                                                                      (coe v3)
                                                                                      (coe v5) in
                                                                            coe
                                                                              (case coe v19 of
                                                                                 MAlonzo.Code.Relation.Binary.Definitions.C_tri'60'_172 v20
                                                                                   -> coe
                                                                                        MAlonzo.Code.Relation.Binary.Definitions.C_tri'60'_172
                                                                                        (coe
                                                                                           C_tail'60'_116
                                                                                           v20)
                                                                                 MAlonzo.Code.Relation.Binary.Definitions.C_tri'8776'_180 v21
                                                                                   -> coe
                                                                                        MAlonzo.Code.Relation.Binary.Definitions.C_tri'8776'_180
                                                                                        erased
                                                                                 MAlonzo.Code.Relation.Binary.Definitions.C_tri'62'_188 v22
                                                                                   -> coe
                                                                                        MAlonzo.Code.Relation.Binary.Definitions.C_tri'62'_188
                                                                                        (coe
                                                                                           C_tail'60'_116
                                                                                           v22)
                                                                                 _ -> MAlonzo.RTE.mazUnreachableError)
                                                                       MAlonzo.Code.Relation.Binary.Definitions.C_tri'62'_188 v18
                                                                         -> coe
                                                                              MAlonzo.Code.Relation.Binary.Definitions.C_tri'62'_188
                                                                              (coe
                                                                                 C_head'60'_108 v18)
                                                                       _ -> MAlonzo.RTE.mazUnreachableError)
                                                             else (let v15
                                                                         = seq
                                                                             (coe v14)
                                                                             (let v15
                                                                                    = ltInt
                                                                                        (coe
                                                                                           addInt
                                                                                           (coe
                                                                                              MAlonzo.Code.Builtin.Binary.d_bitVal_8
                                                                                              (coe
                                                                                                 MAlonzo.Code.Builtin.Binary.d_b'8321'_64
                                                                                                 (coe
                                                                                                    v2)))
                                                                                           (coe
                                                                                              mulInt
                                                                                              (coe
                                                                                                 (2 ::
                                                                                                    Integer))
                                                                                              (coe
                                                                                                 MAlonzo.Code.Builtin.Binary.du_bitsToNat_12
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                                    (MAlonzo.Code.Builtin.Binary.d_b'8322'_66
                                                                                                       (coe
                                                                                                          v2))
                                                                                                    (coe
                                                                                                       MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                                       (MAlonzo.Code.Builtin.Binary.d_b'8323'_68
                                                                                                          (coe
                                                                                                             v2))
                                                                                                       (coe
                                                                                                          MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                                          (MAlonzo.Code.Builtin.Binary.d_b'8324'_70
                                                                                                             (coe
                                                                                                                v2))
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                                             (MAlonzo.Code.Builtin.Binary.d_b'8325'_72
                                                                                                                (coe
                                                                                                                   v2))
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                                                (MAlonzo.Code.Builtin.Binary.d_b'8326'_74
                                                                                                                   (coe
                                                                                                                      v2))
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                                                   (MAlonzo.Code.Builtin.Binary.d_b'8327'_76
                                                                                                                      (coe
                                                                                                                         v2))
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Data.Vec.Base.C__'8759'__38
                                                                                                                      (MAlonzo.Code.Builtin.Binary.d_b'8328'_78
                                                                                                                         (coe
                                                                                                                            v2))
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Data.Vec.Base.C_'91''93'_32)))))))))))
                                                                                        (coe
                                                                                           MAlonzo.Code.Builtin.Binary.d_byteToNat_124
                                                                                           (coe
                                                                                              v4)) in
                                                                              coe
                                                                                (if coe v15
                                                                                   then coe
                                                                                          seq
                                                                                          (coe
                                                                                             MAlonzo.Code.Relation.Nullary.Reflects.d_T'45'reflects_70
                                                                                             (coe
                                                                                                v15))
                                                                                          (coe
                                                                                             MAlonzo.Code.Relation.Binary.Definitions.C_tri'60'_172
                                                                                             (coe
                                                                                                MAlonzo.Code.Data.Nat.Properties.du_'60''7495''8658''60'_2824
                                                                                                (coe
                                                                                                   v10)))
                                                                                   else coe
                                                                                          seq
                                                                                          (coe
                                                                                             MAlonzo.Code.Relation.Nullary.Reflects.d_T'45'reflects_70
                                                                                             (coe
                                                                                                v15))
                                                                                          (coe
                                                                                             MAlonzo.Code.Relation.Binary.Definitions.C_tri'62'_188
                                                                                             (coe
                                                                                                MAlonzo.Code.Data.Nat.Properties.du_'8804''8743''8802''8658''60'_3060
                                                                                                (coe
                                                                                                   v10)
                                                                                                (coe
                                                                                                   MAlonzo.Code.Data.Nat.Properties.du_'8814''8658''8805'_3044
                                                                                                   (coe
                                                                                                      v10)
                                                                                                   (coe
                                                                                                      v11)))))) in
                                                                   coe
                                                                     (case coe v15 of
                                                                        MAlonzo.Code.Relation.Binary.Definitions.C_tri'60'_172 v16
                                                                          -> let v19
                                                                                   = coe
                                                                                       C_mk'60'_22
                                                                                       (coe v16) in
                                                                             coe
                                                                               (coe
                                                                                  MAlonzo.Code.Relation.Binary.Definitions.C_tri'60'_172
                                                                                  (coe
                                                                                     C_head'60'_108
                                                                                     v19))
                                                                        MAlonzo.Code.Relation.Binary.Definitions.C_tri'8776'_180 v17
                                                                          -> let v19
                                                                                   = coe
                                                                                       MAlonzo.Code.Data.Empty.du_'8869''45'elim_12 in
                                                                             coe
                                                                               (case coe v19 of
                                                                                  MAlonzo.Code.Relation.Binary.Definitions.C_tri'60'_172 v20
                                                                                    -> coe
                                                                                         MAlonzo.Code.Relation.Binary.Definitions.C_tri'60'_172
                                                                                         (coe
                                                                                            C_head'60'_108
                                                                                            v20)
                                                                                  MAlonzo.Code.Relation.Binary.Definitions.C_tri'8776'_180 v21
                                                                                    -> let v23
                                                                                             = d_'60''45'cmp_138
                                                                                                 (coe
                                                                                                    v3)
                                                                                                 (coe
                                                                                                    v5) in
                                                                                       coe
                                                                                         (case coe
                                                                                                 v23 of
                                                                                            MAlonzo.Code.Relation.Binary.Definitions.C_tri'60'_172 v24
                                                                                              -> coe
                                                                                                   MAlonzo.Code.Relation.Binary.Definitions.C_tri'60'_172
                                                                                                   (coe
                                                                                                      C_tail'60'_116
                                                                                                      v24)
                                                                                            MAlonzo.Code.Relation.Binary.Definitions.C_tri'8776'_180 v25
                                                                                              -> coe
                                                                                                   MAlonzo.Code.Relation.Binary.Definitions.C_tri'8776'_180
                                                                                                   erased
                                                                                            MAlonzo.Code.Relation.Binary.Definitions.C_tri'62'_188 v26
                                                                                              -> coe
                                                                                                   MAlonzo.Code.Relation.Binary.Definitions.C_tri'62'_188
                                                                                                   (coe
                                                                                                      C_tail'60'_116
                                                                                                      v26)
                                                                                            _ -> MAlonzo.RTE.mazUnreachableError)
                                                                                  MAlonzo.Code.Relation.Binary.Definitions.C_tri'62'_188 v22
                                                                                    -> coe
                                                                                         MAlonzo.Code.Relation.Binary.Definitions.C_tri'62'_188
                                                                                         (coe
                                                                                            C_head'60'_108
                                                                                            v22)
                                                                                  _ -> MAlonzo.RTE.mazUnreachableError)
                                                                        MAlonzo.Code.Relation.Binary.Definitions.C_tri'62'_188 v18
                                                                          -> let v19
                                                                                   = coe
                                                                                       C_mk'60'_22
                                                                                       (coe v18) in
                                                                             coe
                                                                               (coe
                                                                                  MAlonzo.Code.Relation.Binary.Definitions.C_tri'62'_188
                                                                                  (coe
                                                                                     C_head'60'_108
                                                                                     v19))
                                                                        _ -> MAlonzo.RTE.mazUnreachableError))
                                                      _ -> MAlonzo.RTE.mazUnreachableError)))
                                      _ -> MAlonzo.RTE.mazUnreachableError)
                       _ -> MAlonzo.RTE.mazUnreachableError)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.ByteString.Order.<-isStrictPartialOrder
d_'60''45'isStrictPartialOrder_256 ::
  MAlonzo.Code.Relation.Binary.Structures.T_IsStrictPartialOrder_370
d_'60''45'isStrictPartialOrder_256
  = coe
      MAlonzo.Code.Relation.Binary.Structures.C_constructor_412
      (coe
         MAlonzo.Code.Relation.Binary.PropositionalEquality.Properties.du_isEquivalence_396)
      d_'60''45'trans_124
      (coe
         MAlonzo.Code.Relation.Binary.PropositionalEquality.Core.du_resp'8322'_160)
-- Builtin.ByteString.Order.<-isStrictTotalOrder
d_'60''45'isStrictTotalOrder_258 ::
  MAlonzo.Code.Relation.Binary.Structures.T_IsStrictTotalOrder_624
d_'60''45'isStrictTotalOrder_258
  = coe
      MAlonzo.Code.Relation.Binary.Structures.C_constructor_680
      (coe d_'60''45'isStrictPartialOrder_256) (coe d_'60''45'cmp_138)
-- Builtin.ByteString.Order.NonStrict._≤_
d__'8804'__262 ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 -> ()
d__'8804'__262 = erased
-- Builtin.ByteString.Order.NonStrict.<-≤-trans
d_'60''45''8804''45'trans_264 ::
  (MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   T__'60'__92 -> T__'60'__92 -> T__'60'__92) ->
  (MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   T__'60'__92 -> T__'60'__92) ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  T__'60'__92 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 -> T__'60'__92
d_'60''45''8804''45'trans_264
  = coe
      MAlonzo.Code.Relation.Binary.Construct.StrictToNonStrict.du_'60''45''8804''45'trans_108
-- Builtin.ByteString.Order.NonStrict.<⇒≤
d_'60''8658''8804'_266 ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  T__'60'__92 -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_'60''8658''8804'_266 v0 v1
  = coe
      MAlonzo.Code.Relation.Binary.Construct.StrictToNonStrict.du_'60''8658''8804'_26
-- Builtin.ByteString.Order.NonStrict.antisym
d_antisym_268 ::
  MAlonzo.Code.Relation.Binary.Structures.T_IsEquivalence_28 ->
  (MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   T__'60'__92 -> T__'60'__92 -> T__'60'__92) ->
  (MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   T__'60'__92 -> MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_antisym_268 = erased
-- Builtin.ByteString.Order.NonStrict.decidable
d_decidable_270 ::
  (MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_decidable_270
  = coe
      MAlonzo.Code.Relation.Binary.Construct.StrictToNonStrict.du_decidable_260
-- Builtin.ByteString.Order.NonStrict.decidable'
d_decidable''_272 ::
  (MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Relation.Binary.Definitions.T_Tri_158) ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_decidable''_272
  = coe
      MAlonzo.Code.Relation.Binary.Construct.StrictToNonStrict.du_decidable''_530
-- Builtin.ByteString.Order.NonStrict.decidable′
d_decidable'8242'_274 ::
  (MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Relation.Binary.Definitions.T_Tri_158) ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_decidable'8242'_274
  = coe
      MAlonzo.Code.Relation.Binary.Construct.StrictToNonStrict.du_decidable'8242'_270
-- Builtin.ByteString.Order.NonStrict.isDecTotalOrder
d_isDecTotalOrder_276 ::
  MAlonzo.Code.Relation.Binary.Structures.T_IsStrictTotalOrder_624 ->
  MAlonzo.Code.Relation.Binary.Structures.T_IsDecTotalOrder_546
d_isDecTotalOrder_276
  = coe
      MAlonzo.Code.Relation.Binary.Construct.StrictToNonStrict.du_isDecTotalOrder_476
-- Builtin.ByteString.Order.NonStrict.isPartialOrder
d_isPartialOrder_278 ::
  MAlonzo.Code.Relation.Binary.Structures.T_IsStrictPartialOrder_370 ->
  MAlonzo.Code.Relation.Binary.Structures.T_IsPartialOrder_248
d_isPartialOrder_278
  = coe
      MAlonzo.Code.Relation.Binary.Construct.StrictToNonStrict.du_isPartialOrder_386
-- Builtin.ByteString.Order.NonStrict.isPreorder₁
d_isPreorder'8321'_280 ::
  MAlonzo.Code.Relation.Binary.Structures.T_IsPreorder_76 ->
  MAlonzo.Code.Relation.Binary.Structures.T_IsPreorder_76
d_isPreorder'8321'_280
  = coe
      MAlonzo.Code.Relation.Binary.Construct.StrictToNonStrict.du_isPreorder'8321'_308
-- Builtin.ByteString.Order.NonStrict.isPreorder₂
d_isPreorder'8322'_282 ::
  MAlonzo.Code.Relation.Binary.Structures.T_IsStrictPartialOrder_370 ->
  MAlonzo.Code.Relation.Binary.Structures.T_IsPreorder_76
d_isPreorder'8322'_282
  = coe
      MAlonzo.Code.Relation.Binary.Construct.StrictToNonStrict.du_isPreorder'8322'_350
-- Builtin.ByteString.Order.NonStrict.isTotalOrder
d_isTotalOrder_284 ::
  MAlonzo.Code.Relation.Binary.Structures.T_IsStrictTotalOrder_624 ->
  MAlonzo.Code.Relation.Binary.Structures.T_IsTotalOrder_488
d_isTotalOrder_284
  = coe
      MAlonzo.Code.Relation.Binary.Construct.StrictToNonStrict.du_isTotalOrder_422
-- Builtin.ByteString.Order.NonStrict.reflexive
d_reflexive_286 ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_reflexive_286 v0 v1
  = coe
      MAlonzo.Code.Relation.Binary.Construct.StrictToNonStrict.du_reflexive_28
-- Builtin.ByteString.Order.NonStrict.total
d_total_288 ::
  (MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Relation.Binary.Definitions.T_Tri_158) ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_total_288
  = coe
      MAlonzo.Code.Relation.Binary.Construct.StrictToNonStrict.du_total_212
-- Builtin.ByteString.Order.NonStrict.trans
d_trans_290 ::
  MAlonzo.Code.Relation.Binary.Structures.T_IsEquivalence_28 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  (MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   T__'60'__92 -> T__'60'__92 -> T__'60'__92) ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_trans_290
  = coe
      MAlonzo.Code.Relation.Binary.Construct.StrictToNonStrict.du_trans_64
-- Builtin.ByteString.Order.NonStrict.≤-<-trans
d_'8804''45''60''45'trans_292 ::
  (MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   T__'60'__92 -> T__'60'__92 -> T__'60'__92) ->
  (MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   T__'60'__92 -> T__'60'__92) ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  T__'60'__92 -> T__'60'__92
d_'8804''45''60''45'trans_292
  = coe
      MAlonzo.Code.Relation.Binary.Construct.StrictToNonStrict.du_'8804''45''60''45'trans_126
-- Builtin.ByteString.Order.NonStrict.≤-resp-≈
d_'8804''45'resp'45''8776'_294 ::
  MAlonzo.Code.Relation.Binary.Structures.T_IsEquivalence_28 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_'8804''45'resp'45''8776'_294
  = coe
      MAlonzo.Code.Relation.Binary.Construct.StrictToNonStrict.du_'8804''45'resp'45''8776'_188
-- Builtin.ByteString.Order.NonStrict.≤-respʳ-≈
d_'8804''45'resp'691''45''8776'_296 ::
  (MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   T__'60'__92 -> T__'60'__92) ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_'8804''45'resp'691''45''8776'_296
  = coe
      MAlonzo.Code.Relation.Binary.Construct.StrictToNonStrict.du_'8804''45'resp'691''45''8776'_148
-- Builtin.ByteString.Order.NonStrict.≤-respˡ-≈
d_'8804''45'resp'737''45''8776'_298 ::
  (MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   T__'60'__92 -> T__'60'__92) ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_'8804''45'resp'737''45''8776'_298
  = coe
      MAlonzo.Code.Relation.Binary.Construct.StrictToNonStrict.du_'8804''45'resp'737''45''8776'_166
-- Builtin.ByteString.Order.≤-isDecTotalOrder
d_'8804''45'isDecTotalOrder_300 ::
  MAlonzo.Code.Relation.Binary.Structures.T_IsDecTotalOrder_546
d_'8804''45'isDecTotalOrder_300
  = coe
      MAlonzo.Code.Relation.Binary.Construct.StrictToNonStrict.du_isDecTotalOrder_476
      (coe d_'60''45'isStrictTotalOrder_258)
-- Builtin.ByteString.Order._<?_
d__'60''63'__302 ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d__'60''63'__302 v0 v1
  = let v2 = d_'60''45'cmp_138 (coe v0) (coe v1) in
    coe
      (case coe v2 of
         MAlonzo.Code.Relation.Binary.Definitions.C_tri'60'_172 v3
           -> coe
                MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 (coe v3))
         MAlonzo.Code.Relation.Binary.Definitions.C_tri'8776'_180 v4
           -> coe
                MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
         MAlonzo.Code.Relation.Binary.Definitions.C_tri'62'_188 v5
           -> coe
                MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
         _ -> MAlonzo.RTE.mazUnreachableError)
-- Builtin.ByteString.Order._≤?_
d__'8804''63'__330 ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d__'8804''63'__330
  = coe
      MAlonzo.Code.Relation.Binary.Construct.StrictToNonStrict.du_decidable'8242'_270
      (coe d_'60''45'cmp_138)
-- Builtin.ByteString.Order._<ᵇ_
d__'60''7495'__332 ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 -> Bool
d__'60''7495'__332 v0 v1
  = coe
      MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
      (coe d__'60''63'__302 (coe v0) (coe v1))
-- Builtin.ByteString.Order._≤ᵇ_
d__'8804''7495'__338 ::
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 ->
  MAlonzo.Code.Builtin.ByteString.Base.T_ByteString_6 -> Bool
d__'8804''7495'__338 v0 v1
  = coe
      MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
      (coe d__'8804''63'__330 v0 v1)
