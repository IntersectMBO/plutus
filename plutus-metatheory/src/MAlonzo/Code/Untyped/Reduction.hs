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

module MAlonzo.Code.Untyped.Reduction where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.RawU
import qualified MAlonzo.Code.Relation.Binary.Reasoning.Syntax
import qualified MAlonzo.Code.Untyped
import qualified MAlonzo.Code.Untyped.RenamingSubstitution
import qualified MAlonzo.Code.Untyped.Semantics.Value

-- Untyped.Reduction.reduceBuiltin
d_reduceBuiltin_42
  = error
      "MAlonzo Runtime Error: postulate evaluated: Untyped.Reduction.reduceBuiltin"
-- Untyped.Reduction._—→_
d__'8212''8594'__44 a0 a1 = ()
data T__'8212''8594'__44
  = C_β'45'ƛ_46 MAlonzo.Code.Untyped.Semantics.Value.T_Value_30 |
    C_β'45'builtin_48 MAlonzo.Code.Untyped.Semantics.Value.T_BApp_28 |
    C_β'45'force_50 |
    C_β'45'case_52 MAlonzo.Code.Untyped.T__'8866'_14
                   MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 |
    C_ξ'45''183''8321'_54 T__'8212''8594'__44 |
    C_ξ'45''183''8322'_56 MAlonzo.Code.Untyped.Semantics.Value.T_Value_30
                          T__'8212''8594'__44 |
    C_ξ'45'force_58 T__'8212''8594'__44 |
    C_ξ'45'case_60 T__'8212''8594'__44 |
    C_ξ'45'constr'45'here_62 T__'8212''8594'__44 |
    C_ξ'45'constr'45'there_64 MAlonzo.Code.Untyped.Semantics.Value.T_Value_30
                              T__'8212''8594'__44 |
    C_E'45'case_66 | C_E'45'force'45'ƛ_68 | C_E'45'force'45'con_70 |
    C_E'45'force'45'constr_72 |
    C_E'45'force'45'builtin_74 Integer
                               MAlonzo.Code.Untyped.Semantics.Value.T_BApp_28 |
    C_E'45''183''45'builtin_76 Integer Integer
                               MAlonzo.Code.Untyped.Semantics.Value.T_BApp_28 |
    C_E'45''183''45'con_78 | C_E'45''183''45'delay_80 |
    C_E'45''183''45'constr_82 MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 |
    C_E'45'case'45'ƛ_84 | C_E'45'case'45'delay_86 |
    C_E'45'case'45'con_88 |
    C_E'45'case'45'builtin_90 Integer Integer
                              MAlonzo.Code.Untyped.Semantics.Value.T_BApp_28 |
    C_E'45''183''8321'_92 |
    C_E'45''183''8322'_94 MAlonzo.Code.Untyped.Semantics.Value.T_Value_30 |
    C_E'45'force_96 | C_E'45'constr'45'here_98 |
    C_E'45'constr'45'there_100 MAlonzo.Code.Untyped.Semantics.Value.T_Value_30
                               T__'8212''8594'__44 |
    C_E'45'case'45'error_102
-- Untyped.Reduction._—→*_
d__'8212''8594''42'__104 a0 a1 = ()
data T__'8212''8594''42'__104
  = C_'91''93'_106 |
    C__'8759'__108 MAlonzo.Code.Untyped.T__'8866'_14
                   T__'8212''8594'__44 T__'8212''8594''42'__104
-- Untyped.Reduction.—→*-trans
d_'8212''8594''42''45'trans_110 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8212''8594''42'__104 ->
  T__'8212''8594''42'__104 -> T__'8212''8594''42'__104
d_'8212''8594''42''45'trans_110 ~v0 ~v1 ~v2 v3 v4
  = du_'8212''8594''42''45'trans_110 v3 v4
du_'8212''8594''42''45'trans_110 ::
  T__'8212''8594''42'__104 ->
  T__'8212''8594''42'__104 -> T__'8212''8594''42'__104
du_'8212''8594''42''45'trans_110 v0 v1
  = case coe v0 of
      C_'91''93'_106 -> coe v1
      C__'8759'__108 v3 v5 v6
        -> case coe v1 of
             C_'91''93'_106 -> coe C__'8759'__108 v3 v5 v6
             C__'8759'__108 v8 v10 v11
               -> coe
                    C__'8759'__108 v3 v5
                    (coe
                       du_'8212''8594''42''45'trans_110 (coe v6)
                       (coe C__'8759'__108 v8 v10 v11))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Untyped.Reduction.β-ƛ*
d_β'45'ƛ'42'_126 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.Semantics.Value.T_Value_30 ->
  T__'8212''8594''42'__104 ->
  T__'8212''8594''42'__104 -> T__'8212''8594''42'__104
d_β'45'ƛ'42'_126 v0 ~v1 v2 ~v3 v4 v5 v6
  = du_β'45'ƛ'42'_126 v0 v2 v4 v5 v6
du_β'45'ƛ'42'_126 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.Semantics.Value.T_Value_30 ->
  T__'8212''8594''42'__104 ->
  T__'8212''8594''42'__104 -> T__'8212''8594''42'__104
du_β'45'ƛ'42'_126 v0 v1 v2 v3 v4
  = case coe v3 of
      C_'91''93'_106
        -> coe
             C__'8759'__108
             (MAlonzo.Code.Untyped.RenamingSubstitution.d__'91'_'93'_478
                (coe (0 :: Integer)) (coe v1) (coe v0))
             (coe C_β'45'ƛ_46 v2) v4
      C__'8759'__108 v6 v8 v9
        -> coe
             C__'8759'__108
             (coe
                MAlonzo.Code.Untyped.C__'183'__22
                (coe MAlonzo.Code.Untyped.C_ƛ_20 (coe v1)) (coe v6))
             (coe
                C_ξ'45''183''8322'_56
                (coe MAlonzo.Code.Untyped.Semantics.Value.C_ƛ_42) v8)
             (coe
                du_β'45'ƛ'42'_126 (coe v0) (coe v1) (coe v2) (coe v9) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Untyped.Reduction.ξ-constr-here*
d_ξ'45'constr'45'here'42'_140 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  Integer ->
  [MAlonzo.Code.Untyped.T__'8866'_14] ->
  T__'8212''8594''42'__104 -> T__'8212''8594''42'__104
d_ξ'45'constr'45'here'42'_140 ~v0 ~v1 v2 v3 v4
  = du_ξ'45'constr'45'here'42'_140 v2 v3 v4
du_ξ'45'constr'45'here'42'_140 ::
  Integer ->
  [MAlonzo.Code.Untyped.T__'8866'_14] ->
  T__'8212''8594''42'__104 -> T__'8212''8594''42'__104
du_ξ'45'constr'45'here'42'_140 v0 v1 v2
  = case coe v2 of
      C_'91''93'_106 -> coe C_'91''93'_106
      C__'8759'__108 v4 v6 v7
        -> coe
             C__'8759'__108
             (coe
                MAlonzo.Code.Untyped.C_constr_34 (coe v0)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4) (coe v1)))
             (coe C_ξ'45'constr'45'here_62 v6)
             (coe du_ξ'45'constr'45'here'42'_140 (coe v0) (coe v1) (coe v7))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Untyped.Reduction.constr—→*constr
d_constr'8212''8594''42'constr_148 ::
  Integer ->
  [MAlonzo.Code.Untyped.T__'8866'_14] ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  [MAlonzo.Code.Untyped.T__'8866'_14] ->
  T__'8212''8594'__44 ->
  T__'8212''8594''42'__104 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_constr'8212''8594''42'constr_148 ~v0 v1 v2 ~v3 v4 ~v5
  = du_constr'8212''8594''42'constr_148 v1 v2 v4
du_constr'8212''8594''42'constr_148 ::
  [MAlonzo.Code.Untyped.T__'8866'_14] ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8212''8594'__44 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_constr'8212''8594''42'constr_148 v0 v1 v2
  = case coe v2 of
      C_ξ'45'constr'45'here_62 v7
        -> case coe v0 of
             (:) v8 v9
               -> case coe v1 of
                    MAlonzo.Code.Untyped.C_constr_34 v10 v11
                      -> case coe v11 of
                           (:) v12 v13
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                  (coe
                                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v12)
                                     (coe v9))
                                  erased
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_ξ'45'constr'45'there_64 v7 v8
        -> case coe v0 of
             (:) v9 v10
               -> case coe v1 of
                    MAlonzo.Code.Untyped.C_constr_34 v11 v12
                      -> case coe v12 of
                           (:) v13 v14
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                  (coe
                                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v9)
                                     (coe v14))
                                  erased
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Untyped.Reduction.ξ-constr-there*
d_ξ'45'constr'45'there'42'_166 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  Integer ->
  [MAlonzo.Code.Untyped.T__'8866'_14] ->
  [MAlonzo.Code.Untyped.T__'8866'_14] ->
  MAlonzo.Code.Untyped.Semantics.Value.T_Value_30 ->
  T__'8212''8594''42'__104 -> T__'8212''8594''42'__104
d_ξ'45'constr'45'there'42'_166 v0 v1 v2 ~v3 v4 v5
  = du_ξ'45'constr'45'there'42'_166 v0 v1 v2 v4 v5
du_ξ'45'constr'45'there'42'_166 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  Integer ->
  [MAlonzo.Code.Untyped.T__'8866'_14] ->
  MAlonzo.Code.Untyped.Semantics.Value.T_Value_30 ->
  T__'8212''8594''42'__104 -> T__'8212''8594''42'__104
du_ξ'45'constr'45'there'42'_166 v0 v1 v2 v3 v4
  = case coe v4 of
      C_'91''93'_106 -> coe C_'91''93'_106
      C__'8759'__108 v6 v8 v9
        -> let v10
                 = coe
                     du_constr'8212''8594''42'constr_148 (coe v2) (coe v6) (coe v8) in
           coe
             (case coe v10 of
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v11 v12
                  -> let v13
                           = coe
                               du_ξ'45'constr'45'there'42'_166 (coe v0) (coe v1) (coe v11)
                               (coe v3) (coe v9) in
                     coe
                       (coe
                          C__'8759'__108
                          (coe
                             MAlonzo.Code.Untyped.C_constr_34 (coe v1)
                             (coe
                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v11)))
                          (coe C_ξ'45'constr'45'there_64 v3 v8) v13)
                _ -> MAlonzo.RTE.mazUnreachableError)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Untyped.Reduction.ξ-force*
d_ξ'45'force'42'_202 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8212''8594''42'__104 -> T__'8212''8594''42'__104
d_ξ'45'force'42'_202 ~v0 ~v1 v2 = du_ξ'45'force'42'_202 v2
du_ξ'45'force'42'_202 ::
  T__'8212''8594''42'__104 -> T__'8212''8594''42'__104
du_ξ'45'force'42'_202 v0
  = case coe v0 of
      C_'91''93'_106 -> coe C_'91''93'_106
      C__'8759'__108 v2 v4 v5
        -> coe
             C__'8759'__108 (coe MAlonzo.Code.Untyped.C_force_24 (coe v2))
             (coe C_ξ'45'force_58 v4) (coe du_ξ'45'force'42'_202 (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Untyped.Reduction.ξ-·₁*
d_ξ'45''183''8321''42'_208 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8212''8594''42'__104 -> T__'8212''8594''42'__104
d_ξ'45''183''8321''42'_208 ~v0 ~v1 v2 v3
  = du_ξ'45''183''8321''42'_208 v2 v3
du_ξ'45''183''8321''42'_208 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8212''8594''42'__104 -> T__'8212''8594''42'__104
du_ξ'45''183''8321''42'_208 v0 v1
  = case coe v1 of
      C_'91''93'_106 -> coe C_'91''93'_106
      C__'8759'__108 v3 v5 v6
        -> coe
             C__'8759'__108
             (coe MAlonzo.Code.Untyped.C__'183'__22 (coe v3) (coe v0))
             (coe C_ξ'45''183''8321'_54 v5)
             (coe du_ξ'45''183''8321''42'_208 (coe v0) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Untyped.Reduction.ξ-·₂*
d_ξ'45''183''8322''42'_214 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.Semantics.Value.T_Value_30 ->
  T__'8212''8594''42'__104 -> T__'8212''8594''42'__104
d_ξ'45''183''8322''42'_214 v0 ~v1 ~v2 v3 v4
  = du_ξ'45''183''8322''42'_214 v0 v3 v4
du_ξ'45''183''8322''42'_214 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.Semantics.Value.T_Value_30 ->
  T__'8212''8594''42'__104 -> T__'8212''8594''42'__104
du_ξ'45''183''8322''42'_214 v0 v1 v2
  = case coe v2 of
      C_'91''93'_106 -> coe C_'91''93'_106
      C__'8759'__108 v4 v6 v7
        -> coe
             C__'8759'__108
             (coe MAlonzo.Code.Untyped.C__'183'__22 (coe v0) (coe v4))
             (coe C_ξ'45''183''8322'_56 v1 v6)
             (coe du_ξ'45''183''8322''42'_214 (coe v0) (coe v1) (coe v7))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Untyped.Reduction._↓
d__'8595'_224 a0 = ()
data T__'8595'_224
  = C_terminates_228 MAlonzo.Code.Untyped.T__'8866'_14
                     MAlonzo.Code.Untyped.Semantics.Value.T_Value_30
                     T__'8212''8594''42'__104
-- Untyped.Reduction._∷↓_
d__'8759''8595'__230 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8212''8594'__44 -> T__'8595'_224 -> T__'8595'_224
d__'8759''8595'__230 ~v0 v1 v2 v3 = du__'8759''8595'__230 v1 v2 v3
du__'8759''8595'__230 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8212''8594'__44 -> T__'8595'_224 -> T__'8595'_224
du__'8759''8595'__230 v0 v1 v2
  = case coe v2 of
      C_terminates_228 v4 v5 v6
        -> coe C_terminates_228 v4 v5 (coe C__'8759'__108 v0 v1 v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Untyped.Reduction.Value-↓
d_Value'45''8595'_238 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.Semantics.Value.T_Value_30 -> T__'8595'_224
d_Value'45''8595'_238 v0 v1
  = coe C_terminates_228 v0 v1 (coe C_'91''93'_106)
-- Untyped.Reduction._↓[_,_]
d__'8595''91'_'44'_'93'_242 a0 a1 a2 = ()
data T__'8595''91'_'44'_'93'_242
  = C_terminates_246 MAlonzo.Code.Untyped.T__'8866'_14
                     MAlonzo.Code.Untyped.Semantics.Value.T_BApp_28
                     T__'8212''8594''42'__104
-- Untyped.Reduction._∷↓[,]_
d__'8759''8595''91''44''93'__248 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  Integer ->
  Integer ->
  T__'8212''8594'__44 ->
  T__'8595''91'_'44'_'93'_242 -> T__'8595''91'_'44'_'93'_242
d__'8759''8595''91''44''93'__248 ~v0 v1 ~v2 ~v3 v4 v5
  = du__'8759''8595''91''44''93'__248 v1 v4 v5
du__'8759''8595''91''44''93'__248 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8212''8594'__44 ->
  T__'8595''91'_'44'_'93'_242 -> T__'8595''91'_'44'_'93'_242
du__'8759''8595''91''44''93'__248 v0 v1 v2
  = case coe v2 of
      C_terminates_246 v6 v7 v8
        -> coe C_terminates_246 v6 v7 (coe C__'8759'__108 v0 v1 v8)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Untyped.Reduction.BApp-↓[,]
d_BApp'45''8595''91''44''93'_256 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Untyped.Semantics.Value.T_BApp_28 ->
  T__'8595''91'_'44'_'93'_242
d_BApp'45''8595''91''44''93'_256 v0 ~v1 ~v2 v3
  = du_BApp'45''8595''91''44''93'_256 v0 v3
du_BApp'45''8595''91''44''93'_256 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.Semantics.Value.T_BApp_28 ->
  T__'8595''91'_'44'_'93'_242
du_BApp'45''8595''91''44''93'_256 v0 v1
  = coe C_terminates_246 v0 v1 (coe C_'91''93'_106)
-- Untyped.Reduction.—→*-Reasoning.start
d_start_262 :: T__'8212''8594''42'__104 -> T__'8212''8594''42'__104
d_start_262 v0 = coe v0
-- Untyped.Reduction.—→*-Reasoning.stop
d_stop_266 ::
  MAlonzo.Code.Untyped.T__'8866'_14 -> T__'8212''8594''42'__104
d_stop_266 ~v0 = du_stop_266
du_stop_266 :: T__'8212''8594''42'__104
du_stop_266 = coe C_'91''93'_106
-- Untyped.Reduction.—→*-Reasoning.step
d_step_268 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T__'8212''8594''42'__104 -> T__'8212''8594''42'__104
d_step_268 ~v0 ~v1 ~v2 ~v3 v4 = du_step_268 v4
du_step_268 :: T__'8212''8594''42'__104 -> T__'8212''8594''42'__104
du_step_268 v0 = coe v0
-- Untyped.Reduction.—→*-Reasoning._.begin_
d_begin__274 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8212''8594''42'__104 -> T__'8212''8594''42'__104
d_begin__274
  = coe
      MAlonzo.Code.Relation.Binary.Reasoning.Syntax.du_begin__46
      (coe (\ v0 v1 v2 -> v2))
-- Untyped.Reduction.—→*-Reasoning._.step-⟶*
d_step'45''10230''42'_278 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8212''8594''42'__104 ->
  T__'8212''8594''42'__104 -> T__'8212''8594''42'__104
d_step'45''10230''42'_278
  = coe
      MAlonzo.Code.Relation.Binary.Reasoning.Syntax.du_step'45''10230''42'_342
      (\ v0 v1 v2 v3 v4 -> coe du_'8212''8594''42''45'trans_110 v3 v4)
-- Untyped.Reduction.—→*-Reasoning._.step-⟶
d_step'45''10230'_282 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8212''8594''42'__104 ->
  T__'8212''8594'__44 -> T__'8212''8594''42'__104
d_step'45''10230'_282
  = coe
      MAlonzo.Code.Relation.Binary.Reasoning.Syntax.du_step'45''10230'_338
      (\ v0 v1 v2 v3 v4 -> coe C__'8759'__108 v1 v3 v4)
-- Untyped.Reduction.—→*-Reasoning._._∎
d__'8718'_286 ::
  MAlonzo.Code.Untyped.T__'8866'_14 -> T__'8212''8594''42'__104
d__'8718'_286
  = coe
      MAlonzo.Code.Relation.Binary.Reasoning.Syntax.du__'8718'_494
      (\ v0 -> coe du_stop_266)
-- Untyped.Reduction.—→*-Reasoning._.step-≡
d_step'45''8801'_290 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8212''8594''42'__104 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T__'8212''8594''42'__104
d_step'45''8801'_290
  = coe
      MAlonzo.Code.Relation.Binary.Reasoning.Syntax.du_step'45''8801'_452
      (coe (\ v0 v1 v2 v3 v4 -> v4))
-- Untyped.Reduction.—→*-Reasoning._.step-≡-∣
d_step'45''8801''45''8739'_292 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8212''8594''42'__104 -> T__'8212''8594''42'__104
d_step'45''8801''45''8739'_292 ~v0 ~v1 v2
  = du_step'45''8801''45''8739'_292 v2
du_step'45''8801''45''8739'_292 ::
  T__'8212''8594''42'__104 -> T__'8212''8594''42'__104
du_step'45''8801''45''8739'_292 v0 = coe v0
-- Untyped.Reduction.—→*-Reasoning._.step-≡-⟨
d_step'45''8801''45''10216'_294 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8212''8594''42'__104 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T__'8212''8594''42'__104
d_step'45''8801''45''10216'_294
  = coe
      MAlonzo.Code.Relation.Binary.Reasoning.Syntax.du_step'45''8801''45''10216'_450
      (coe (\ v0 v1 v2 v3 v4 -> v4))
-- Untyped.Reduction.—→*-Reasoning._.step-≡-⟩
d_step'45''8801''45''10217'_296 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8212''8594''42'__104 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T__'8212''8594''42'__104
d_step'45''8801''45''10217'_296
  = coe
      MAlonzo.Code.Relation.Binary.Reasoning.Syntax.du_step'45''8801''45''10217'_438
      (coe (\ v0 v1 v2 v3 v4 -> v4))
-- Untyped.Reduction.—→*-Reasoning._.step-≡˘
d_step'45''8801''728'_298 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8212''8594''42'__104 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T__'8212''8594''42'__104
d_step'45''8801''728'_298
  = coe
      MAlonzo.Code.Relation.Binary.Reasoning.Syntax.du_step'45''8801''728'_454
      (coe (\ v0 v1 v2 v3 v4 -> v4))
-- Untyped.Reduction.TerminationReasoning.begin_
d_begin__326 ::
  (MAlonzo.Code.Untyped.T__'8866'_14 -> ()) ->
  (MAlonzo.Code.Untyped.T__'8866'_14 ->
   MAlonzo.Code.Untyped.T__'8866'_14 ->
   T__'8212''8594'__44 -> AgdaAny -> AgdaAny) ->
  (MAlonzo.Code.Untyped.T__'8866'_14 -> ()) ->
  (MAlonzo.Code.Untyped.T__'8866'_14 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Untyped.T__'8866'_14 -> AgdaAny -> AgdaAny
d_begin__326 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_begin__326 v5
du_begin__326 :: AgdaAny -> AgdaAny
du_begin__326 v0 = coe v0
-- Untyped.Reduction.TerminationReasoning._≡⟨_⟩_
d__'8801''10216'_'10217'__332 ::
  (MAlonzo.Code.Untyped.T__'8866'_14 -> ()) ->
  (MAlonzo.Code.Untyped.T__'8866'_14 ->
   MAlonzo.Code.Untyped.T__'8866'_14 ->
   T__'8212''8594'__44 -> AgdaAny -> AgdaAny) ->
  (MAlonzo.Code.Untyped.T__'8866'_14 -> ()) ->
  (MAlonzo.Code.Untyped.T__'8866'_14 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny -> AgdaAny
d__'8801''10216'_'10217'__332 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7
  = du__'8801''10216'_'10217'__332 v7
du__'8801''10216'_'10217'__332 :: AgdaAny -> AgdaAny
du__'8801''10216'_'10217'__332 v0 = coe v0
-- Untyped.Reduction.TerminationReasoning._≡⟨⟩_
d__'8801''10216''10217'__338 ::
  (MAlonzo.Code.Untyped.T__'8866'_14 -> ()) ->
  (MAlonzo.Code.Untyped.T__'8866'_14 ->
   MAlonzo.Code.Untyped.T__'8866'_14 ->
   T__'8212''8594'__44 -> AgdaAny -> AgdaAny) ->
  (MAlonzo.Code.Untyped.T__'8866'_14 -> ()) ->
  (MAlonzo.Code.Untyped.T__'8866'_14 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Untyped.T__'8866'_14 -> AgdaAny -> AgdaAny
d__'8801''10216''10217'__338 ~v0 ~v1 ~v2 ~v3 ~v4 v5
  = du__'8801''10216''10217'__338 v5
du__'8801''10216''10217'__338 :: AgdaAny -> AgdaAny
du__'8801''10216''10217'__338 v0 = coe v0
-- Untyped.Reduction.TerminationReasoning._—→⟨_⟩_
d__'8212''8594''10216'_'10217'__344 ::
  (MAlonzo.Code.Untyped.T__'8866'_14 -> ()) ->
  (MAlonzo.Code.Untyped.T__'8866'_14 ->
   MAlonzo.Code.Untyped.T__'8866'_14 ->
   T__'8212''8594'__44 -> AgdaAny -> AgdaAny) ->
  (MAlonzo.Code.Untyped.T__'8866'_14 -> ()) ->
  (MAlonzo.Code.Untyped.T__'8866'_14 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8212''8594'__44 -> AgdaAny -> AgdaAny
d__'8212''8594''10216'_'10217'__344 ~v0 v1 ~v2 ~v3 v4 v5 v6 v7
  = du__'8212''8594''10216'_'10217'__344 v1 v4 v5 v6 v7
du__'8212''8594''10216'_'10217'__344 ::
  (MAlonzo.Code.Untyped.T__'8866'_14 ->
   MAlonzo.Code.Untyped.T__'8866'_14 ->
   T__'8212''8594'__44 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8212''8594'__44 -> AgdaAny -> AgdaAny
du__'8212''8594''10216'_'10217'__344 v0 v1 v2 v3 v4
  = coe v0 v2 v1 v3 v4
-- Untyped.Reduction.TerminationReasoning._—→*⟨_⟩_
d__'8212''8594''42''10216'_'10217'__354 ::
  (MAlonzo.Code.Untyped.T__'8866'_14 -> ()) ->
  (MAlonzo.Code.Untyped.T__'8866'_14 ->
   MAlonzo.Code.Untyped.T__'8866'_14 ->
   T__'8212''8594'__44 -> AgdaAny -> AgdaAny) ->
  (MAlonzo.Code.Untyped.T__'8866'_14 -> ()) ->
  (MAlonzo.Code.Untyped.T__'8866'_14 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8212''8594''42'__104 -> AgdaAny -> AgdaAny
d__'8212''8594''42''10216'_'10217'__354 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du__'8212''8594''42''10216'_'10217'__354 v1 v5 v6 v7
du__'8212''8594''42''10216'_'10217'__354 ::
  (MAlonzo.Code.Untyped.T__'8866'_14 ->
   MAlonzo.Code.Untyped.T__'8866'_14 ->
   T__'8212''8594'__44 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8212''8594''42'__104 -> AgdaAny -> AgdaAny
du__'8212''8594''42''10216'_'10217'__354 v0 v1 v2 v3
  = case coe v2 of
      C_'91''93'_106 -> coe v3
      C__'8759'__108 v5 v7 v8
        -> coe
             du__'8212''8594''10216'_'10217'__344 (coe v0) (coe v5) (coe v1)
             (coe v7)
             (coe
                du__'8212''8594''42''10216'_'10217'__354 (coe v0) (coe v5) (coe v8)
                (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Untyped.Reduction.TerminationReasoning._ᵥ⟨_⟩
d__'7525''10216'_'10217'_370 ::
  (MAlonzo.Code.Untyped.T__'8866'_14 -> ()) ->
  (MAlonzo.Code.Untyped.T__'8866'_14 ->
   MAlonzo.Code.Untyped.T__'8866'_14 ->
   T__'8212''8594'__44 -> AgdaAny -> AgdaAny) ->
  (MAlonzo.Code.Untyped.T__'8866'_14 -> ()) ->
  (MAlonzo.Code.Untyped.T__'8866'_14 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Untyped.T__'8866'_14 -> AgdaAny -> AgdaAny
d__'7525''10216'_'10217'_370 ~v0 ~v1 ~v2 v3 v4 v5
  = du__'7525''10216'_'10217'_370 v3 v4 v5
du__'7525''10216'_'10217'_370 ::
  (MAlonzo.Code.Untyped.T__'8866'_14 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Untyped.T__'8866'_14 -> AgdaAny -> AgdaAny
du__'7525''10216'_'10217'_370 v0 v1 v2 = coe v0 v1 v2
-- Untyped.Reduction.TerminationReasoning._↓⟨_⟩
d__'8595''10216'_'10217'_376 ::
  (MAlonzo.Code.Untyped.T__'8866'_14 -> ()) ->
  (MAlonzo.Code.Untyped.T__'8866'_14 ->
   MAlonzo.Code.Untyped.T__'8866'_14 ->
   T__'8212''8594'__44 -> AgdaAny -> AgdaAny) ->
  (MAlonzo.Code.Untyped.T__'8866'_14 -> ()) ->
  (MAlonzo.Code.Untyped.T__'8866'_14 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Untyped.T__'8866'_14 -> AgdaAny -> AgdaAny
d__'8595''10216'_'10217'_376 ~v0 ~v1 ~v2 ~v3 ~v4 v5
  = du__'8595''10216'_'10217'_376 v5
du__'8595''10216'_'10217'_376 :: AgdaAny -> AgdaAny
du__'8595''10216'_'10217'_376 v0 = coe v0
-- Untyped.Reduction.TerminationReasoning._∎
d__'8718'_380 ::
  (MAlonzo.Code.Untyped.T__'8866'_14 -> ()) ->
  (MAlonzo.Code.Untyped.T__'8866'_14 ->
   MAlonzo.Code.Untyped.T__'8866'_14 ->
   T__'8212''8594'__44 -> AgdaAny -> AgdaAny) ->
  (MAlonzo.Code.Untyped.T__'8866'_14 -> ()) ->
  (MAlonzo.Code.Untyped.T__'8866'_14 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Untyped.T__'8866'_14 -> AgdaAny -> AgdaAny
d__'8718'_380 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du__'8718'_380 v5
du__'8718'_380 :: AgdaAny -> AgdaAny
du__'8718'_380 v0 = coe v0
-- Untyped.Reduction.↓-Reasoning._ᵥ⟨_⟩
d__'7525''10216'_'10217'_386 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.Semantics.Value.T_Value_30 -> T__'8595'_224
d__'7525''10216'_'10217'_386
  = coe du__'7525''10216'_'10217'_370 (coe d_Value'45''8595'_238)
-- Untyped.Reduction.↓-Reasoning._—→*⟨_⟩_
d__'8212''8594''42''10216'_'10217'__388 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8212''8594''42'__104 -> T__'8595'_224 -> T__'8595'_224
d__'8212''8594''42''10216'_'10217'__388 v0 v1 v2 v3
  = coe
      du__'8212''8594''42''10216'_'10217'__354
      (\ v4 v5 v6 v7 -> coe du__'8759''8595'__230 v5 v6 v7) v1 v2 v3
-- Untyped.Reduction.↓-Reasoning._—→⟨_⟩_
d__'8212''8594''10216'_'10217'__390 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8212''8594'__44 -> T__'8595'_224 -> T__'8595'_224
d__'8212''8594''10216'_'10217'__390
  = coe
      du__'8212''8594''10216'_'10217'__344
      (\ v0 v1 v2 v3 -> coe du__'8759''8595'__230 v1 v2 v3)
-- Untyped.Reduction.↓-Reasoning._↓⟨_⟩
d__'8595''10216'_'10217'_392 ::
  MAlonzo.Code.Untyped.T__'8866'_14 -> T__'8595'_224 -> T__'8595'_224
d__'8595''10216'_'10217'_392 ~v0 v1
  = du__'8595''10216'_'10217'_392 v1
du__'8595''10216'_'10217'_392 :: T__'8595'_224 -> T__'8595'_224
du__'8595''10216'_'10217'_392 v0 = coe v0
-- Untyped.Reduction.↓-Reasoning._∎
d__'8718'_394 ::
  MAlonzo.Code.Untyped.T__'8866'_14 -> T__'8595'_224 -> T__'8595'_224
d__'8718'_394 ~v0 v1 = du__'8718'_394 v1
du__'8718'_394 :: T__'8595'_224 -> T__'8595'_224
du__'8718'_394 v0 = coe v0
-- Untyped.Reduction.↓-Reasoning._≡⟨_⟩_
d__'8801''10216'_'10217'__396 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T__'8595'_224 -> T__'8595'_224
d__'8801''10216'_'10217'__396 ~v0 ~v1 ~v2 v3
  = du__'8801''10216'_'10217'__396 v3
du__'8801''10216'_'10217'__396 :: T__'8595'_224 -> T__'8595'_224
du__'8801''10216'_'10217'__396 v0 = coe v0
-- Untyped.Reduction.↓-Reasoning._≡⟨⟩_
d__'8801''10216''10217'__398 ::
  MAlonzo.Code.Untyped.T__'8866'_14 -> T__'8595'_224 -> T__'8595'_224
d__'8801''10216''10217'__398 ~v0 v1
  = du__'8801''10216''10217'__398 v1
du__'8801''10216''10217'__398 :: T__'8595'_224 -> T__'8595'_224
du__'8801''10216''10217'__398 v0 = coe v0
-- Untyped.Reduction.↓-Reasoning.begin_
d_begin__400 ::
  MAlonzo.Code.Untyped.T__'8866'_14 -> T__'8595'_224 -> T__'8595'_224
d_begin__400 ~v0 v1 = du_begin__400 v1
du_begin__400 :: T__'8595'_224 -> T__'8595'_224
du_begin__400 v0 = coe v0
-- Untyped.Reduction.↓[,]-Reasoning._ᵥ⟨_⟩
d__'7525''10216'_'10217'_412 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.Semantics.Value.T_BApp_28 ->
  T__'8595''91'_'44'_'93'_242
d__'7525''10216'_'10217'_412 ~v0 ~v1
  = du__'7525''10216'_'10217'_412
du__'7525''10216'_'10217'_412 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.Semantics.Value.T_BApp_28 ->
  T__'8595''91'_'44'_'93'_242
du__'7525''10216'_'10217'_412
  = coe
      du__'7525''10216'_'10217'_370
      (coe (\ v0 -> coe du_BApp'45''8595''91''44''93'_256 (coe v0)))
-- Untyped.Reduction.↓[,]-Reasoning._—→*⟨_⟩_
d__'8212''8594''42''10216'_'10217'__414 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8212''8594''42'__104 ->
  T__'8595''91'_'44'_'93'_242 -> T__'8595''91'_'44'_'93'_242
d__'8212''8594''42''10216'_'10217'__414 ~v0 ~v1
  = du__'8212''8594''42''10216'_'10217'__414
du__'8212''8594''42''10216'_'10217'__414 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8212''8594''42'__104 ->
  T__'8595''91'_'44'_'93'_242 -> T__'8595''91'_'44'_'93'_242
du__'8212''8594''42''10216'_'10217'__414 v0 v1 v2 v3
  = coe
      du__'8212''8594''42''10216'_'10217'__354
      (coe (\ v4 v5 -> coe du__'8759''8595''91''44''93'__248 (coe v5)))
      v1 v2 v3
-- Untyped.Reduction.↓[,]-Reasoning._—→⟨_⟩_
d__'8212''8594''10216'_'10217'__416 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8212''8594'__44 ->
  T__'8595''91'_'44'_'93'_242 -> T__'8595''91'_'44'_'93'_242
d__'8212''8594''10216'_'10217'__416 ~v0 ~v1
  = du__'8212''8594''10216'_'10217'__416
du__'8212''8594''10216'_'10217'__416 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8212''8594'__44 ->
  T__'8595''91'_'44'_'93'_242 -> T__'8595''91'_'44'_'93'_242
du__'8212''8594''10216'_'10217'__416
  = coe
      du__'8212''8594''10216'_'10217'__344
      (coe (\ v0 v1 -> coe du__'8759''8595''91''44''93'__248 (coe v1)))
-- Untyped.Reduction.↓[,]-Reasoning._↓⟨_⟩
d__'8595''10216'_'10217'_418 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8595''91'_'44'_'93'_242 -> T__'8595''91'_'44'_'93'_242
d__'8595''10216'_'10217'_418 ~v0 ~v1 ~v2 v3
  = du__'8595''10216'_'10217'_418 v3
du__'8595''10216'_'10217'_418 ::
  T__'8595''91'_'44'_'93'_242 -> T__'8595''91'_'44'_'93'_242
du__'8595''10216'_'10217'_418 v0 = coe v0
-- Untyped.Reduction.↓[,]-Reasoning._∎
d__'8718'_420 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8595''91'_'44'_'93'_242 -> T__'8595''91'_'44'_'93'_242
d__'8718'_420 ~v0 ~v1 ~v2 v3 = du__'8718'_420 v3
du__'8718'_420 ::
  T__'8595''91'_'44'_'93'_242 -> T__'8595''91'_'44'_'93'_242
du__'8718'_420 v0 = coe v0
-- Untyped.Reduction.↓[,]-Reasoning._≡⟨_⟩_
d__'8801''10216'_'10217'__422 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T__'8595''91'_'44'_'93'_242 -> T__'8595''91'_'44'_'93'_242
d__'8801''10216'_'10217'__422 ~v0 ~v1 ~v2 ~v3 ~v4 v5
  = du__'8801''10216'_'10217'__422 v5
du__'8801''10216'_'10217'__422 ::
  T__'8595''91'_'44'_'93'_242 -> T__'8595''91'_'44'_'93'_242
du__'8801''10216'_'10217'__422 v0 = coe v0
-- Untyped.Reduction.↓[,]-Reasoning._≡⟨⟩_
d__'8801''10216''10217'__424 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8595''91'_'44'_'93'_242 -> T__'8595''91'_'44'_'93'_242
d__'8801''10216''10217'__424 ~v0 ~v1 ~v2 v3
  = du__'8801''10216''10217'__424 v3
du__'8801''10216''10217'__424 ::
  T__'8595''91'_'44'_'93'_242 -> T__'8595''91'_'44'_'93'_242
du__'8801''10216''10217'__424 v0 = coe v0
-- Untyped.Reduction.↓[,]-Reasoning.begin_
d_begin__426 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8595''91'_'44'_'93'_242 -> T__'8595''91'_'44'_'93'_242
d_begin__426 ~v0 ~v1 ~v2 v3 = du_begin__426 v3
du_begin__426 ::
  T__'8595''91'_'44'_'93'_242 -> T__'8595''91'_'44'_'93'_242
du_begin__426 v0 = coe v0
-- Untyped.Reduction.↓[,]-Examples._._._ᵥ⟨_⟩
d__'7525''10216'_'10217'_448 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.Semantics.Value.T_BApp_28 ->
  T__'8595''91'_'44'_'93'_242
d__'7525''10216'_'10217'_448
  = coe
      du__'7525''10216'_'10217'_370
      (coe (\ v0 -> coe du_BApp'45''8595''91''44''93'_256 (coe v0)))
-- Untyped.Reduction.↓[,]-Examples._._._—→*⟨_⟩_
d__'8212''8594''42''10216'_'10217'__450 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8212''8594''42'__104 ->
  T__'8595''91'_'44'_'93'_242 -> T__'8595''91'_'44'_'93'_242
d__'8212''8594''42''10216'_'10217'__450 v0 v1 v2 v3
  = coe
      du__'8212''8594''42''10216'_'10217'__354
      (coe (\ v4 v5 -> coe du__'8759''8595''91''44''93'__248 (coe v5)))
      v1 v2 v3
-- Untyped.Reduction.↓[,]-Examples._._._—→⟨_⟩_
d__'8212''8594''10216'_'10217'__452 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8212''8594'__44 ->
  T__'8595''91'_'44'_'93'_242 -> T__'8595''91'_'44'_'93'_242
d__'8212''8594''10216'_'10217'__452
  = coe
      du__'8212''8594''10216'_'10217'__344
      (coe (\ v0 v1 -> coe du__'8759''8595''91''44''93'__248 (coe v1)))
-- Untyped.Reduction.↓[,]-Examples._._._↓⟨_⟩
d__'8595''10216'_'10217'_454 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8595''91'_'44'_'93'_242 -> T__'8595''91'_'44'_'93'_242
d__'8595''10216'_'10217'_454 ~v0 v1
  = du__'8595''10216'_'10217'_454 v1
du__'8595''10216'_'10217'_454 ::
  T__'8595''91'_'44'_'93'_242 -> T__'8595''91'_'44'_'93'_242
du__'8595''10216'_'10217'_454 v0 = coe v0
-- Untyped.Reduction.↓[,]-Examples._._._∎
d__'8718'_456 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8595''91'_'44'_'93'_242 -> T__'8595''91'_'44'_'93'_242
d__'8718'_456 ~v0 v1 = du__'8718'_456 v1
du__'8718'_456 ::
  T__'8595''91'_'44'_'93'_242 -> T__'8595''91'_'44'_'93'_242
du__'8718'_456 v0 = coe v0
-- Untyped.Reduction.↓[,]-Examples._._._≡⟨_⟩_
d__'8801''10216'_'10217'__458 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T__'8595''91'_'44'_'93'_242 -> T__'8595''91'_'44'_'93'_242
d__'8801''10216'_'10217'__458 ~v0 ~v1 ~v2 v3
  = du__'8801''10216'_'10217'__458 v3
du__'8801''10216'_'10217'__458 ::
  T__'8595''91'_'44'_'93'_242 -> T__'8595''91'_'44'_'93'_242
du__'8801''10216'_'10217'__458 v0 = coe v0
-- Untyped.Reduction.↓[,]-Examples._._._≡⟨⟩_
d__'8801''10216''10217'__460 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8595''91'_'44'_'93'_242 -> T__'8595''91'_'44'_'93'_242
d__'8801''10216''10217'__460 ~v0 v1
  = du__'8801''10216''10217'__460 v1
du__'8801''10216''10217'__460 ::
  T__'8595''91'_'44'_'93'_242 -> T__'8595''91'_'44'_'93'_242
du__'8801''10216''10217'__460 v0 = coe v0
-- Untyped.Reduction.↓[,]-Examples._._.begin_
d_begin__462 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'8595''91'_'44'_'93'_242 -> T__'8595''91'_'44'_'93'_242
d_begin__462 ~v0 v1 = du_begin__462 v1
du_begin__462 ::
  T__'8595''91'_'44'_'93'_242 -> T__'8595''91'_'44'_'93'_242
du_begin__462 v0 = coe v0
