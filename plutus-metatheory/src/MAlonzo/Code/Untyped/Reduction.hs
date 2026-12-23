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
import qualified MAlonzo.Code.Untyped
import qualified MAlonzo.Code.Untyped.RenamingSubstitution
import qualified MAlonzo.Code.Untyped.Semantics.Value

-- Untyped.Reduction.reduceBuiltin
d_reduceBuiltin_40
  = error
      "MAlonzo Runtime Error: postulate evaluated: Untyped.Reduction.reduceBuiltin"
-- Untyped.Reduction._⟶_
d__'10230'__42 a0 a1 = ()
data T__'10230'__42
  = C_β'45'ƛ_44 MAlonzo.Code.Untyped.Semantics.Value.T_Value_30 |
    C_β'45'builtin_46 MAlonzo.Code.Untyped.Semantics.Value.T_BApp_28 |
    C_β'45'force_48 |
    C_β'45'case_50 MAlonzo.Code.Untyped.T__'8866'_14
                   MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 |
    C_ξ'45''183''8321'_52 T__'10230'__42 |
    C_ξ'45''183''8322'_54 MAlonzo.Code.Untyped.Semantics.Value.T_Value_30
                          T__'10230'__42 |
    C_ξ'45'force_56 T__'10230'__42 | C_ξ'45'case_58 T__'10230'__42 |
    C_ξ'45'constr'45'here_60 T__'10230'__42 |
    C_ξ'45'constr'45'there_62 MAlonzo.Code.Untyped.Semantics.Value.T_Value_30
                              T__'10230'__42 |
    C_E'45'case_64 | C_E'45'force'45'ƛ_66 | C_E'45'force'45'con_68 |
    C_E'45'force'45'constr_70 |
    C_E'45'force'45'builtin_72 Integer
                               MAlonzo.Code.Untyped.Semantics.Value.T_BApp_28 |
    C_E'45''183''45'builtin_74 Integer Integer
                               MAlonzo.Code.Untyped.Semantics.Value.T_BApp_28 |
    C_E'45''183''45'con_76 | C_E'45''183''45'delay_78 |
    C_E'45''183''45'constr_80 MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 |
    C_E'45'case'45'ƛ_82 | C_E'45'case'45'delay_84 |
    C_E'45'case'45'con_86 |
    C_E'45'case'45'builtin_88 Integer Integer
                              MAlonzo.Code.Untyped.Semantics.Value.T_BApp_28 |
    C_E'45''183''8321'_90 |
    C_E'45''183''8322'_92 MAlonzo.Code.Untyped.Semantics.Value.T_Value_30 |
    C_E'45'force_94 | C_E'45'constr'45'here_96 |
    C_E'45'constr'45'there_98 MAlonzo.Code.Untyped.Semantics.Value.T_Value_30
                              T__'10230'__42 |
    C_E'45'case'45'error_100
-- Untyped.Reduction._-*→_
d__'45''42''8594'__102 a0 a1 = ()
data T__'45''42''8594'__102
  = C_'91''93'_104 |
    C__'8759'__106 MAlonzo.Code.Untyped.T__'8866'_14 T__'10230'__42
                   T__'45''42''8594'__102
-- Untyped.Reduction.-*→-trans
d_'45''42''8594''45'trans_108 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'45''42''8594'__102 ->
  T__'45''42''8594'__102 -> T__'45''42''8594'__102
d_'45''42''8594''45'trans_108 ~v0 ~v1 ~v2 v3 v4
  = du_'45''42''8594''45'trans_108 v3 v4
du_'45''42''8594''45'trans_108 ::
  T__'45''42''8594'__102 ->
  T__'45''42''8594'__102 -> T__'45''42''8594'__102
du_'45''42''8594''45'trans_108 v0 v1
  = case coe v0 of
      C_'91''93'_104 -> coe v1
      C__'8759'__106 v3 v5 v6
        -> case coe v1 of
             C_'91''93'_104 -> coe C__'8759'__106 v3 v5 v6
             C__'8759'__106 v8 v10 v11
               -> coe
                    C__'8759'__106 v3 v5
                    (coe
                       du_'45''42''8594''45'trans_108 (coe v6)
                       (coe C__'8759'__106 v8 v10 v11))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Untyped.Reduction.β-ƛ*
d_β'45'ƛ'42'_124 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.Semantics.Value.T_Value_30 ->
  T__'45''42''8594'__102 ->
  T__'45''42''8594'__102 -> T__'45''42''8594'__102
d_β'45'ƛ'42'_124 v0 ~v1 v2 ~v3 v4 v5 v6
  = du_β'45'ƛ'42'_124 v0 v2 v4 v5 v6
du_β'45'ƛ'42'_124 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.Semantics.Value.T_Value_30 ->
  T__'45''42''8594'__102 ->
  T__'45''42''8594'__102 -> T__'45''42''8594'__102
du_β'45'ƛ'42'_124 v0 v1 v2 v3 v4
  = case coe v3 of
      C_'91''93'_104
        -> coe
             C__'8759'__106
             (MAlonzo.Code.Untyped.RenamingSubstitution.d__'91'_'93'_478
                (coe (0 :: Integer)) (coe v1) (coe v0))
             (coe C_β'45'ƛ_44 v2) v4
      C__'8759'__106 v6 v8 v9
        -> coe
             C__'8759'__106
             (coe
                MAlonzo.Code.Untyped.C__'183'__22
                (coe MAlonzo.Code.Untyped.C_ƛ_20 (coe v1)) (coe v6))
             (coe
                C_ξ'45''183''8322'_54
                (coe MAlonzo.Code.Untyped.Semantics.Value.C_ƛ_42) v8)
             (coe
                du_β'45'ƛ'42'_124 (coe v0) (coe v1) (coe v2) (coe v9) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Untyped.Reduction.ξ-constr-here*
d_ξ'45'constr'45'here'42'_138 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  Integer ->
  [MAlonzo.Code.Untyped.T__'8866'_14] ->
  T__'45''42''8594'__102 -> T__'45''42''8594'__102
d_ξ'45'constr'45'here'42'_138 ~v0 ~v1 v2 v3 v4
  = du_ξ'45'constr'45'here'42'_138 v2 v3 v4
du_ξ'45'constr'45'here'42'_138 ::
  Integer ->
  [MAlonzo.Code.Untyped.T__'8866'_14] ->
  T__'45''42''8594'__102 -> T__'45''42''8594'__102
du_ξ'45'constr'45'here'42'_138 v0 v1 v2
  = case coe v2 of
      C_'91''93'_104 -> coe C_'91''93'_104
      C__'8759'__106 v4 v6 v7
        -> coe
             C__'8759'__106
             (coe
                MAlonzo.Code.Untyped.C_constr_34 (coe v0)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4) (coe v1)))
             (coe C_ξ'45'constr'45'here_60 v6)
             (coe du_ξ'45'constr'45'here'42'_138 (coe v0) (coe v1) (coe v7))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Untyped.Reduction.constr-*→constr
d_constr'45''42''8594'constr_146 ::
  Integer ->
  [MAlonzo.Code.Untyped.T__'8866'_14] ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  [MAlonzo.Code.Untyped.T__'8866'_14] ->
  T__'10230'__42 ->
  T__'45''42''8594'__102 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_constr'45''42''8594'constr_146 ~v0 v1 v2 ~v3 v4 ~v5
  = du_constr'45''42''8594'constr_146 v1 v2 v4
du_constr'45''42''8594'constr_146 ::
  [MAlonzo.Code.Untyped.T__'8866'_14] ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'10230'__42 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_constr'45''42''8594'constr_146 v0 v1 v2
  = case coe v2 of
      C_ξ'45'constr'45'here_60 v7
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
      C_ξ'45'constr'45'there_62 v7 v8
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
d_ξ'45'constr'45'there'42'_164 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  Integer ->
  [MAlonzo.Code.Untyped.T__'8866'_14] ->
  [MAlonzo.Code.Untyped.T__'8866'_14] ->
  MAlonzo.Code.Untyped.Semantics.Value.T_Value_30 ->
  T__'45''42''8594'__102 -> T__'45''42''8594'__102
d_ξ'45'constr'45'there'42'_164 v0 v1 v2 ~v3 v4 v5
  = du_ξ'45'constr'45'there'42'_164 v0 v1 v2 v4 v5
du_ξ'45'constr'45'there'42'_164 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  Integer ->
  [MAlonzo.Code.Untyped.T__'8866'_14] ->
  MAlonzo.Code.Untyped.Semantics.Value.T_Value_30 ->
  T__'45''42''8594'__102 -> T__'45''42''8594'__102
du_ξ'45'constr'45'there'42'_164 v0 v1 v2 v3 v4
  = case coe v4 of
      C_'91''93'_104 -> coe C_'91''93'_104
      C__'8759'__106 v6 v8 v9
        -> let v10
                 = coe
                     du_constr'45''42''8594'constr_146 (coe v2) (coe v6) (coe v8) in
           coe
             (case coe v10 of
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v11 v12
                  -> let v13
                           = coe
                               du_ξ'45'constr'45'there'42'_164 (coe v0) (coe v1) (coe v11)
                               (coe v3) (coe v9) in
                     coe
                       (coe
                          C__'8759'__106
                          (coe
                             MAlonzo.Code.Untyped.C_constr_34 (coe v1)
                             (coe
                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v11)))
                          (coe C_ξ'45'constr'45'there_62 v3 v8) v13)
                _ -> MAlonzo.RTE.mazUnreachableError)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Untyped.Reduction.ξ-force*
d_ξ'45'force'42'_200 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'45''42''8594'__102 -> T__'45''42''8594'__102
d_ξ'45'force'42'_200 ~v0 ~v1 v2 = du_ξ'45'force'42'_200 v2
du_ξ'45'force'42'_200 ::
  T__'45''42''8594'__102 -> T__'45''42''8594'__102
du_ξ'45'force'42'_200 v0
  = case coe v0 of
      C_'91''93'_104 -> coe C_'91''93'_104
      C__'8759'__106 v2 v4 v5
        -> coe
             C__'8759'__106 (coe MAlonzo.Code.Untyped.C_force_24 (coe v2))
             (coe C_ξ'45'force_56 v4) (coe du_ξ'45'force'42'_200 (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Untyped.Reduction.ξ-·₁*
d_ξ'45''183''8321''42'_206 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'45''42''8594'__102 -> T__'45''42''8594'__102
d_ξ'45''183''8321''42'_206 ~v0 ~v1 v2 v3
  = du_ξ'45''183''8321''42'_206 v2 v3
du_ξ'45''183''8321''42'_206 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'45''42''8594'__102 -> T__'45''42''8594'__102
du_ξ'45''183''8321''42'_206 v0 v1
  = case coe v1 of
      C_'91''93'_104 -> coe C_'91''93'_104
      C__'8759'__106 v3 v5 v6
        -> coe
             C__'8759'__106
             (coe MAlonzo.Code.Untyped.C__'183'__22 (coe v3) (coe v0))
             (coe C_ξ'45''183''8321'_52 v5)
             (coe du_ξ'45''183''8321''42'_206 (coe v0) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Untyped.Reduction.ξ-·₂*
d_ξ'45''183''8322''42'_212 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.Semantics.Value.T_Value_30 ->
  T__'45''42''8594'__102 -> T__'45''42''8594'__102
d_ξ'45''183''8322''42'_212 v0 ~v1 ~v2 v3 v4
  = du_ξ'45''183''8322''42'_212 v0 v3 v4
du_ξ'45''183''8322''42'_212 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.Semantics.Value.T_Value_30 ->
  T__'45''42''8594'__102 -> T__'45''42''8594'__102
du_ξ'45''183''8322''42'_212 v0 v1 v2
  = case coe v2 of
      C_'91''93'_104 -> coe C_'91''93'_104
      C__'8759'__106 v4 v6 v7
        -> coe
             C__'8759'__106
             (coe MAlonzo.Code.Untyped.C__'183'__22 (coe v0) (coe v4))
             (coe C_ξ'45''183''8322'_54 v1 v6)
             (coe du_ξ'45''183''8322''42'_212 (coe v0) (coe v1) (coe v7))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Untyped.Reduction._↓
d__'8595'_222 a0 = ()
data T__'8595'_222
  = C_terminates_224 MAlonzo.Code.Untyped.T__'8866'_14
                     MAlonzo.Code.Untyped.Semantics.Value.T_Value_30
                     T__'45''42''8594'__102
-- Untyped.Reduction._∷↓_
d__'8759''8595'__226 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'10230'__42 -> T__'8595'_222 -> T__'8595'_222
d__'8759''8595'__226 ~v0 v1 v2 v3 = du__'8759''8595'__226 v1 v2 v3
du__'8759''8595'__226 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'10230'__42 -> T__'8595'_222 -> T__'8595'_222
du__'8759''8595'__226 v0 v1 v2
  = case coe v2 of
      C_terminates_224 v3 v5 v6
        -> coe C_terminates_224 v3 v5 (coe C__'8759'__106 v0 v1 v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Untyped.Reduction._↓b
d__'8595'b_234 a0 a1 a2 a3 = ()
data T__'8595'b_234
  = C_terminates'7495'_236 MAlonzo.Code.Untyped.T__'8866'_14
                           MAlonzo.Code.Untyped.Semantics.Value.T_BApp_28
                           T__'45''42''8594'__102
