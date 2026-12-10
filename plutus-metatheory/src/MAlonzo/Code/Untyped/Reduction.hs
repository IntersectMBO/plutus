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
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Builtin
import qualified MAlonzo.Code.Builtin.Signature
import qualified MAlonzo.Code.Data.Fin.Base
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.NonEmpty.Base
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.RawU
import qualified MAlonzo.Code.Relation.Nullary.Negation.Core
import qualified MAlonzo.Code.Untyped
import qualified MAlonzo.Code.Untyped.CEK
import qualified MAlonzo.Code.Untyped.RenamingSubstitution

-- Untyped.Reduction.Arity
d_Arity_4 = ()
data T_Arity_4 = C_no'45'builtin_6 | C_want_8 Integer Integer
-- Untyped.Reduction.want-injective₀
d_want'45'injective'8320'_18 ::
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_want'45'injective'8320'_18 = erased
-- Untyped.Reduction.want-injective₁
d_want'45'injective'8321'_28 ::
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_want'45'injective'8321'_28 = erased
-- Untyped.Reduction.interleave-error
d_interleave'45'error_32
  = error
      "MAlonzo Runtime Error: postulate evaluated: Untyped.Reduction.interleave-error"
-- Untyped.Reduction.sat
d_sat_36 ::
  Integer -> MAlonzo.Code.Untyped.T__'8866'_14 -> T_Arity_4
d_sat_36 ~v0 v1 = du_sat_36 v1
du_sat_36 :: MAlonzo.Code.Untyped.T__'8866'_14 -> T_Arity_4
du_sat_36 v0
  = case coe v0 of
      MAlonzo.Code.Untyped.C_'96'_18 v1 -> coe C_no'45'builtin_6
      MAlonzo.Code.Untyped.C_ƛ_20 v1 -> coe C_no'45'builtin_6
      MAlonzo.Code.Untyped.C__'183'__22 v1 v2
        -> let v3 = coe du_sat_36 (coe v1) in
           coe
             (case coe v3 of
                C_no'45'builtin_6 -> coe v3
                C_want_8 v4 v5
                  -> case coe v4 of
                       0 -> case coe v5 of
                              0 -> coe C_want_8 (coe (0 :: Integer)) (coe (0 :: Integer))
                              _ -> let v6 = subInt (coe v5) (coe (1 :: Integer)) in
                                   coe (coe C_want_8 (coe (0 :: Integer)) (coe v6))
                       _ -> coe d_interleave'45'error_32 erased
                _ -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Untyped.C_force_24 v1
        -> let v2 = coe du_sat_36 (coe v1) in
           coe
             (case coe v2 of
                C_no'45'builtin_6 -> coe v2
                C_want_8 v3 v4
                  -> case coe v3 of
                       0 -> coe seq (coe v4) (coe d_interleave'45'error_32 erased)
                       _ -> let v5 = subInt (coe v3) (coe (1 :: Integer)) in
                            coe (coe C_want_8 (coe v5) (coe v4))
                _ -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Untyped.C_delay_26 v1 -> coe C_no'45'builtin_6
      MAlonzo.Code.Untyped.C_con_28 v1 -> coe C_no'45'builtin_6
      MAlonzo.Code.Untyped.C_constr_34 v1 v2 -> coe C_no'45'builtin_6
      MAlonzo.Code.Untyped.C_case_40 v1 v2 -> coe C_no'45'builtin_6
      MAlonzo.Code.Untyped.C_builtin_44 v1
        -> coe
             C_want_8 (coe MAlonzo.Code.Builtin.d_arity'8320'_324 (coe v1))
             (coe MAlonzo.Code.Builtin.d_arity_328 (coe v1))
      MAlonzo.Code.Untyped.C_error_46 -> coe C_no'45'builtin_6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Untyped.Reduction.sat-app-step
d_sat'45'app'45'step_114 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sat'45'app'45'step_114 = erased
-- Untyped.Reduction.sat-force-step
d_sat'45'force'45'step_138 ::
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sat'45'force'45'step_138 = erased
-- Untyped.Reduction.nat-threshold
d_nat'45'threshold_158 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nat'45'threshold_158 = erased
-- Untyped.Reduction.Value
d_Value_182 a0 = ()
data T_Value_182
  = C_delay_186 | C_ƛ_190 | C_con_194 | C_builtin_198 |
    C_unsat'8320'_206 Integer Integer T_Value_182 |
    C_unsat'8320''8331''8321'_212 Integer T_Value_182 |
    C_unsat'8321'_220 Integer T_Value_182 T_Value_182 |
    C_constr_226 MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
-- Untyped.Reduction.value-constr-recurse
d_value'45'constr'45'recurse_232 ::
  Integer ->
  [MAlonzo.Code.Untyped.T__'8866'_14] ->
  T_Value_182 -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_value'45'constr'45'recurse_232 ~v0 ~v1 v2
  = du_value'45'constr'45'recurse_232 v2
du_value'45'constr'45'recurse_232 ::
  T_Value_182 -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_value'45'constr'45'recurse_232 v0
  = case coe v0 of
      C_constr_226 v3
        -> case coe v3 of
             MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50 -> coe v3
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v6 v7
               -> coe
                    MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v6 v7
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Untyped.Reduction.iterApp
d_iterApp_240 ::
  Integer ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  [MAlonzo.Code.Untyped.T__'8866'_14] ->
  MAlonzo.Code.Untyped.T__'8866'_14
d_iterApp_240 ~v0 v1 v2 = du_iterApp_240 v1 v2
du_iterApp_240 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  [MAlonzo.Code.Untyped.T__'8866'_14] ->
  MAlonzo.Code.Untyped.T__'8866'_14
du_iterApp_240 v0 v1
  = case coe v1 of
      [] -> coe v0
      (:) v2 v3
        -> coe
             du_iterApp_240
             (coe MAlonzo.Code.Untyped.C__'183'__22 (coe v0) (coe v2)) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Untyped.Reduction.reduceBuiltin
d_reduceBuiltin_250
  = error
      "MAlonzo Runtime Error: postulate evaluated: Untyped.Reduction.reduceBuiltin"
-- Untyped.Reduction._⟶_
d__'10230'__278 a0 a1 = ()
data T__'10230'__278
  = C_β'45''183''45'ƛ_280 T_Value_182 | C_β'45''183''45'builtin_282 |
    C_β'45'force_284 | C_β'45'force'45'builtin_286 |
    C_β'45'case_288 MAlonzo.Code.Untyped.T__'8866'_14 |
    C_ξ'45''183''8321'_290 T__'10230'__278 |
    C_ξ'45''183''8322'_292 T_Value_182 T__'10230'__278 |
    C_ξ'45'force_294 T__'10230'__278 |
    C_ξ'45'case_296 T__'10230'__278 |
    C_ξ'45'constr'45'head_298 T__'10230'__278 |
    C_ξ'45'constr'45'tail_300 T__'10230'__278 | C_E'45'case_302 |
    C_E'45'force'45'ƛ_304 | C_E'45'force'45'con_306 |
    C_E'45'force'45'constr_308 | C_E'45'force'45'builtin_310 Integer |
    C_E'45''183''45'builtin_312 Integer Integer |
    C_E'45''183''45'con_314 | C_E'45''183''45'delay_316 |
    C_E'45''183''45'constr_318 | C_E'45'case'45'ƛ_320 |
    C_E'45'case'45'delay_322 | C_E'45'case'45'con_324 |
    C_E'45'case'45'builtin_326 |
    C_E'45'case'45'unsat'8320'_328 Integer Integer |
    C_E'45'case'45'unsat'8321'_330 Integer | C_E'45''183''8321'_332 |
    C_E'45''183''8322'_334 | C_E'45'force_336 |
    C_E'45'constr'45'head_338 |
    C_E'45'constr'45'tail_340 T__'10230'__278 |
    C_E'45'case'45'error_342
-- Untyped.Reduction._⟶*_
d__'10230''42'__344 a0 a1 = ()
data T__'10230''42'__344
  = C_refl_346 |
    C__'10814'__348 MAlonzo.Code.Untyped.T__'8866'_14 T__'10230'__278
                    T__'10230''42'__344
-- Untyped.Reduction.trans
d_trans_350 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'10230''42'__344 -> T__'10230''42'__344 -> T__'10230''42'__344
d_trans_350 ~v0 ~v1 ~v2 v3 v4 = du_trans_350 v3 v4
du_trans_350 ::
  T__'10230''42'__344 -> T__'10230''42'__344 -> T__'10230''42'__344
du_trans_350 v0 v1
  = case coe v0 of
      C_refl_346 -> coe v1
      C__'10814'__348 v3 v5 v6
        -> case coe v1 of
             C_refl_346 -> coe C__'10814'__348 v3 v5 v6
             C__'10814'__348 v8 v10 v11
               -> coe
                    C__'10814'__348 v3 v5
                    (coe du_trans_350 (coe v6) (coe C__'10814'__348 v8 v10 v11))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Untyped.Reduction.irred
d_irred_366 :: MAlonzo.Code.Untyped.T__'8866'_14 -> ()
d_irred_366 = erased
-- Untyped.Reduction.value
d_value_372 :: MAlonzo.Code.Untyped.T__'8866'_14 -> ()
d_value_372 = erased
-- Untyped.Reduction.irred-constr
d_irred'45'constr_376 ::
  [MAlonzo.Code.Untyped.T__'8866'_14] ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'10230'__278 -> MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_irred'45'constr_376 = erased
-- Untyped.Reduction.unsaturated
d_unsaturated_428 a0 = ()
data T_unsaturated_428
  = C_arg'45'arg_436 Integer T_Value_182 T_Value_182 |
    C_force'45'force'45'args_444 Integer Integer T_Value_182 |
    C_force'45'args_450 Integer T_Value_182
-- Untyped.Reduction.irred-unsaturated
d_irred'45'unsaturated_454
  = error
      "MAlonzo Runtime Error: postulate evaluated: Untyped.Reduction.irred-unsaturated"
-- Untyped.Reduction.V-v
d_V'45'v_456 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T_Value_182 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_V'45'v_456 ~v0 v1 = du_V'45'v_456 v1
du_V'45'v_456 ::
  T_Value_182 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_V'45'v_456 v0
  = coe
      seq (coe v0)
      (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased)
-- Untyped.Reduction.V-v*
d_V'45'v'42'_458 ::
  [MAlonzo.Code.Untyped.T__'8866'_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_V'45'v'42'_458 v0 v1
  = case coe v1 of
      MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50 -> coe v1
      MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v4 v5
        -> case coe v0 of
             (:) v6 v7
               -> coe
                    MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                    (coe du_V'45'v_456 (coe v4)) (d_V'45'v'42'_458 (coe v7) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Untyped.Reduction.value-Value
d_value'45'Value_482
  = error
      "MAlonzo Runtime Error: postulate evaluated: Untyped.Reduction.value-Value"
-- Untyped.Reduction.Progress
d_Progress_484 a0 = ()
data T_Progress_484
  = C_step_486 MAlonzo.Code.Untyped.T__'8866'_14 T__'10230'__278 |
    C_done_488 T_Value_182 | C_fail_490
-- Untyped.Reduction.progress
d_progress_494 ::
  MAlonzo.Code.Untyped.T__'8866'_14 -> T_Progress_484
d_progress_494 v0
  = case coe v0 of
      MAlonzo.Code.Untyped.C_ƛ_20 v1 -> coe C_done_488 (coe C_ƛ_190)
      MAlonzo.Code.Untyped.C__'183'__22 v1 v2
        -> let v3 = d_progress_494 (coe v1) in
           coe
             (case coe v3 of
                C_step_486 v5 v6
                  -> coe
                       C_step_486
                       (coe MAlonzo.Code.Untyped.C__'183'__22 (coe v5) (coe v2))
                       (coe C_ξ'45''183''8321'_290 v6)
                C_done_488 v5
                  -> let v6 = d_progress_494 (coe v2) in
                     coe
                       (case coe v6 of
                          C_step_486 v8 v9
                            -> coe
                                 C_step_486
                                 (coe MAlonzo.Code.Untyped.C__'183'__22 (coe v1) (coe v8))
                                 (coe C_ξ'45''183''8322'_292 v5 v9)
                          C_done_488 v8
                            -> case coe v5 of
                                 C_delay_186
                                   -> coe
                                        C_step_486 (coe MAlonzo.Code.Untyped.C_error_46)
                                        (coe C_E'45''183''45'delay_316)
                                 C_ƛ_190
                                   -> case coe v1 of
                                        MAlonzo.Code.Untyped.C_ƛ_20 v10
                                          -> coe
                                               C_step_486
                                               (MAlonzo.Code.Untyped.RenamingSubstitution.d__'91'_'93'_478
                                                  (coe (0 :: Integer)) (coe v10) (coe v2))
                                               (coe C_β'45''183''45'ƛ_280 v8)
                                        _ -> MAlonzo.RTE.mazUnreachableError
                                 C_con_194
                                   -> coe
                                        C_step_486 (coe MAlonzo.Code.Untyped.C_error_46)
                                        (coe C_E'45''183''45'con_314)
                                 C_builtin_198
                                   -> case coe v1 of
                                        MAlonzo.Code.Untyped.C_builtin_44 v10
                                          -> let v11
                                                   = addInt
                                                       (coe (1 :: Integer))
                                                       (coe
                                                          MAlonzo.Code.Data.List.Base.du_foldr_216
                                                          (let v11
                                                                 = \ v11 ->
                                                                     addInt
                                                                       (coe (1 :: Integer))
                                                                       (coe v11) in
                                                           coe (coe (\ v12 -> v11)))
                                                          (coe (0 :: Integer))
                                                          (coe
                                                             MAlonzo.Code.Data.List.NonEmpty.Base.d_tail_32
                                                             (coe
                                                                MAlonzo.Code.Builtin.Signature.d_args_88
                                                                (coe
                                                                   MAlonzo.Code.Builtin.d_signature_322
                                                                   (coe v10))))) in
                                             coe
                                               (let v12
                                                      = addInt
                                                          (coe
                                                             MAlonzo.Code.Builtin.Signature.d_fv'9839'_86
                                                             (coe
                                                                MAlonzo.Code.Builtin.d_signature_322
                                                                (coe v10)))
                                                          (coe
                                                             MAlonzo.Code.Builtin.Signature.d_fv'8902'_84
                                                             (coe
                                                                MAlonzo.Code.Builtin.d_signature_322
                                                                (coe v10))) in
                                                coe
                                                  (case coe v12 of
                                                     0 -> case coe v11 of
                                                            1 -> coe
                                                                   C_step_486
                                                                   (coe
                                                                      d_reduceBuiltin_250
                                                                      (0 :: Integer) v0)
                                                                   (coe C_β'45''183''45'builtin_282)
                                                            _ -> let v13
                                                                       = subInt
                                                                           (coe v11)
                                                                           (coe (2 :: Integer)) in
                                                                 coe
                                                                   (coe
                                                                      C_done_488
                                                                      (coe
                                                                         C_unsat'8321'_220 v13 v5
                                                                         v8))
                                                     _ -> let v13
                                                                = subInt
                                                                    (coe v12)
                                                                    (coe (1 :: Integer)) in
                                                          coe
                                                            (coe
                                                               C_step_486
                                                               (coe MAlonzo.Code.Untyped.C_error_46)
                                                               (coe
                                                                  C_E'45''183''45'builtin_312 v13
                                                                  v11))))
                                        _ -> MAlonzo.RTE.mazUnreachableError
                                 C_unsat'8320'_206 v10 v11 v13
                                   -> coe
                                        C_step_486 (coe MAlonzo.Code.Untyped.C_error_46)
                                        (coe C_E'45''183''45'builtin_312 v10 v11)
                                 C_unsat'8320''8331''8321'_212 v10 v12
                                   -> case coe v1 of
                                        MAlonzo.Code.Untyped.C_force_24 v13
                                          -> let v14 = coe du_sat_36 (coe v13) in
                                             coe
                                               (case coe v14 of
                                                  C_no'45'builtin_6
                                                    -> case coe v14 of
                                                         C_no'45'builtin_6
                                                           -> coe
                                                                MAlonzo.Code.Relation.Nullary.Negation.Core.du_contradiction_44
                                                                erased
                                                         C_want_8 v15 v16
                                                           -> case coe v15 of
                                                                0 -> case coe v16 of
                                                                       0 -> coe
                                                                              C_step_486
                                                                              (coe
                                                                                 MAlonzo.Code.Untyped.C__'183'__22
                                                                                 (coe
                                                                                    d_reduceBuiltin_250
                                                                                    (0 :: Integer)
                                                                                    v1)
                                                                                 (coe v2))
                                                                              (coe
                                                                                 C_ξ'45''183''8321'_290
                                                                                 (coe
                                                                                    C_β'45'force'45'builtin_286))
                                                                       1 -> coe
                                                                              C_step_486
                                                                              (coe
                                                                                 d_reduceBuiltin_250
                                                                                 (0 :: Integer) v0)
                                                                              (coe
                                                                                 C_β'45''183''45'builtin_282)
                                                                       _ -> let v17
                                                                                  = subInt
                                                                                      (coe v16)
                                                                                      (coe
                                                                                         (2 ::
                                                                                            Integer)) in
                                                                            coe
                                                                              (coe
                                                                                 C_done_488
                                                                                 (coe
                                                                                    C_unsat'8321'_220
                                                                                    v17 v5 v8))
                                                                _ -> let v17
                                                                           = subInt
                                                                               (coe v15)
                                                                               (coe
                                                                                  (1 :: Integer)) in
                                                                     coe
                                                                       (coe
                                                                          C_step_486
                                                                          (coe
                                                                             MAlonzo.Code.Untyped.C_error_46)
                                                                          (coe
                                                                             C_E'45''183''45'builtin_312
                                                                             v17 v16))
                                                         _ -> MAlonzo.RTE.mazUnreachableError
                                                  C_want_8 v15 v16
                                                    -> case coe v15 of
                                                         0 -> let v17
                                                                    = seq
                                                                        (coe v16)
                                                                        (coe
                                                                           d_interleave'45'error_32
                                                                           erased) in
                                                              coe
                                                                (case coe v17 of
                                                                   C_no'45'builtin_6
                                                                     -> coe
                                                                          MAlonzo.Code.Relation.Nullary.Negation.Core.du_contradiction_44
                                                                          erased
                                                                   C_want_8 v18 v19
                                                                     -> case coe v18 of
                                                                          0 -> case coe v19 of
                                                                                 0 -> coe
                                                                                        C_step_486
                                                                                        (coe
                                                                                           MAlonzo.Code.Untyped.C__'183'__22
                                                                                           (coe
                                                                                              d_reduceBuiltin_250
                                                                                              (0 ::
                                                                                                 Integer)
                                                                                              v1)
                                                                                           (coe v2))
                                                                                        (coe
                                                                                           C_ξ'45''183''8321'_290
                                                                                           (coe
                                                                                              C_β'45'force'45'builtin_286))
                                                                                 1 -> coe
                                                                                        C_step_486
                                                                                        (coe
                                                                                           d_reduceBuiltin_250
                                                                                           (0 ::
                                                                                              Integer)
                                                                                           v0)
                                                                                        (coe
                                                                                           C_β'45''183''45'builtin_282)
                                                                                 _ -> let v20
                                                                                            = subInt
                                                                                                (coe
                                                                                                   v19)
                                                                                                (coe
                                                                                                   (2 ::
                                                                                                      Integer)) in
                                                                                      coe
                                                                                        (coe
                                                                                           C_done_488
                                                                                           (coe
                                                                                              C_unsat'8321'_220
                                                                                              v20 v5
                                                                                              v8))
                                                                          _ -> let v20
                                                                                     = subInt
                                                                                         (coe v18)
                                                                                         (coe
                                                                                            (1 ::
                                                                                               Integer)) in
                                                                               coe
                                                                                 (coe
                                                                                    C_step_486
                                                                                    (coe
                                                                                       MAlonzo.Code.Untyped.C_error_46)
                                                                                    (coe
                                                                                       C_E'45''183''45'builtin_312
                                                                                       v20 v19))
                                                                   _ -> MAlonzo.RTE.mazUnreachableError)
                                                         1 -> case coe v16 of
                                                                0 -> coe
                                                                       C_step_486
                                                                       (coe
                                                                          MAlonzo.Code.Untyped.C__'183'__22
                                                                          (coe
                                                                             d_reduceBuiltin_250
                                                                             (0 :: Integer) v1)
                                                                          (coe v2))
                                                                       (coe
                                                                          C_ξ'45''183''8321'_290
                                                                          (coe
                                                                             C_β'45'force'45'builtin_286))
                                                                1 -> coe
                                                                       C_step_486
                                                                       (coe
                                                                          d_reduceBuiltin_250
                                                                          (0 :: Integer) v0)
                                                                       (coe
                                                                          C_β'45''183''45'builtin_282)
                                                                _ -> let v17
                                                                           = subInt
                                                                               (coe v16)
                                                                               (coe
                                                                                  (2 :: Integer)) in
                                                                     coe
                                                                       (coe
                                                                          C_done_488
                                                                          (coe
                                                                             C_unsat'8321'_220 v17
                                                                             v5 v8))
                                                         _ -> let v17
                                                                    = subInt
                                                                        (coe v15)
                                                                        (coe (2 :: Integer)) in
                                                              coe
                                                                (coe
                                                                   C_step_486
                                                                   (coe
                                                                      MAlonzo.Code.Untyped.C_error_46)
                                                                   (coe
                                                                      C_E'45''183''45'builtin_312
                                                                      v17 v16))
                                                  _ -> MAlonzo.RTE.mazUnreachableError)
                                        _ -> MAlonzo.RTE.mazUnreachableError
                                 C_unsat'8321'_220 v11 v13 v14
                                   -> case coe v1 of
                                        MAlonzo.Code.Untyped.C__'183'__22 v15 v16
                                          -> let v17 = coe du_sat_36 (coe v15) in
                                             coe
                                               (case coe v17 of
                                                  C_no'45'builtin_6
                                                    -> case coe v17 of
                                                         C_no'45'builtin_6
                                                           -> coe
                                                                MAlonzo.Code.Relation.Nullary.Negation.Core.du_contradiction_44
                                                                erased
                                                         C_want_8 v18 v19
                                                           -> case coe v18 of
                                                                0 -> case coe v19 of
                                                                       0 -> coe
                                                                              C_step_486
                                                                              (coe
                                                                                 MAlonzo.Code.Untyped.C__'183'__22
                                                                                 (coe
                                                                                    d_reduceBuiltin_250
                                                                                    (0 :: Integer)
                                                                                    v1)
                                                                                 (coe v2))
                                                                              (coe
                                                                                 C_ξ'45''183''8321'_290
                                                                                 (coe
                                                                                    C_β'45''183''45'builtin_282))
                                                                       1 -> coe
                                                                              C_step_486
                                                                              (coe
                                                                                 d_reduceBuiltin_250
                                                                                 (0 :: Integer) v0)
                                                                              (coe
                                                                                 C_β'45''183''45'builtin_282)
                                                                       _ -> let v20
                                                                                  = subInt
                                                                                      (coe v19)
                                                                                      (coe
                                                                                         (2 ::
                                                                                            Integer)) in
                                                                            coe
                                                                              (coe
                                                                                 C_done_488
                                                                                 (coe
                                                                                    C_unsat'8321'_220
                                                                                    v20 v5 v8))
                                                                _ -> let v20
                                                                           = subInt
                                                                               (coe v18)
                                                                               (coe
                                                                                  (1 :: Integer)) in
                                                                     coe
                                                                       (coe
                                                                          C_step_486
                                                                          (coe
                                                                             MAlonzo.Code.Untyped.C_error_46)
                                                                          (coe
                                                                             C_E'45''183''45'builtin_312
                                                                             v20 v19))
                                                         _ -> MAlonzo.RTE.mazUnreachableError
                                                  C_want_8 v18 v19
                                                    -> case coe v18 of
                                                         0 -> case coe v19 of
                                                                0 -> let v20 = 0 :: Integer in
                                                                     coe
                                                                       (let v21 = 0 :: Integer in
                                                                        coe
                                                                          (case coe v20 of
                                                                             0 -> case coe v21 of
                                                                                    0 -> coe
                                                                                           C_step_486
                                                                                           (coe
                                                                                              MAlonzo.Code.Untyped.C__'183'__22
                                                                                              (coe
                                                                                                 d_reduceBuiltin_250
                                                                                                 (0 ::
                                                                                                    Integer)
                                                                                                 v1)
                                                                                              (coe
                                                                                                 v2))
                                                                                           (coe
                                                                                              C_ξ'45''183''8321'_290
                                                                                              (coe
                                                                                                 C_β'45''183''45'builtin_282))
                                                                                    1 -> coe
                                                                                           C_step_486
                                                                                           (coe
                                                                                              d_reduceBuiltin_250
                                                                                              (1 ::
                                                                                                 Integer)
                                                                                              v0)
                                                                                           (coe
                                                                                              C_β'45''183''45'builtin_282)
                                                                                    _ -> let v22
                                                                                               = -2 ::
                                                                                                   Integer in
                                                                                         coe
                                                                                           (coe
                                                                                              C_done_488
                                                                                              (coe
                                                                                                 C_unsat'8321'_220
                                                                                                 v22
                                                                                                 v5
                                                                                                 v8))
                                                                             _ -> let v22
                                                                                        = -1 ::
                                                                                            Integer in
                                                                                  coe
                                                                                    (coe
                                                                                       C_step_486
                                                                                       (coe
                                                                                          MAlonzo.Code.Untyped.C_error_46)
                                                                                       (coe
                                                                                          C_E'45''183''45'builtin_312
                                                                                          v22
                                                                                          v21))))
                                                                _ -> let v20
                                                                           = subInt
                                                                               (coe v19)
                                                                               (coe
                                                                                  (1 :: Integer)) in
                                                                     coe
                                                                       (let v21 = 0 :: Integer in
                                                                        coe
                                                                          (case coe v21 of
                                                                             0 -> case coe v19 of
                                                                                    1 -> coe
                                                                                           C_step_486
                                                                                           (coe
                                                                                              MAlonzo.Code.Untyped.C__'183'__22
                                                                                              (coe
                                                                                                 d_reduceBuiltin_250
                                                                                                 (0 ::
                                                                                                    Integer)
                                                                                                 v1)
                                                                                              (coe
                                                                                                 v2))
                                                                                           (coe
                                                                                              C_ξ'45''183''8321'_290
                                                                                              (coe
                                                                                                 C_β'45''183''45'builtin_282))
                                                                                    2 -> coe
                                                                                           C_step_486
                                                                                           (coe
                                                                                              d_reduceBuiltin_250
                                                                                              (0 ::
                                                                                                 Integer)
                                                                                              v0)
                                                                                           (coe
                                                                                              C_β'45''183''45'builtin_282)
                                                                                    _ -> let v22
                                                                                               = subInt
                                                                                                   (coe
                                                                                                      v19)
                                                                                                   (coe
                                                                                                      (3 ::
                                                                                                         Integer)) in
                                                                                         coe
                                                                                           (coe
                                                                                              C_done_488
                                                                                              (coe
                                                                                                 C_unsat'8321'_220
                                                                                                 v22
                                                                                                 v5
                                                                                                 v8))
                                                                             _ -> let v22
                                                                                        = -1 ::
                                                                                            Integer in
                                                                                  coe
                                                                                    (coe
                                                                                       C_step_486
                                                                                       (coe
                                                                                          MAlonzo.Code.Untyped.C_error_46)
                                                                                       (coe
                                                                                          C_E'45''183''45'builtin_312
                                                                                          v22
                                                                                          v20))))
                                                         _ -> let v20
                                                                    = coe
                                                                        d_interleave'45'error_32
                                                                        erased in
                                                              coe
                                                                (case coe v20 of
                                                                   C_no'45'builtin_6
                                                                     -> coe
                                                                          MAlonzo.Code.Relation.Nullary.Negation.Core.du_contradiction_44
                                                                          erased
                                                                   C_want_8 v21 v22
                                                                     -> case coe v21 of
                                                                          0 -> case coe v22 of
                                                                                 0 -> coe
                                                                                        C_step_486
                                                                                        (coe
                                                                                           MAlonzo.Code.Untyped.C__'183'__22
                                                                                           (coe
                                                                                              d_reduceBuiltin_250
                                                                                              (0 ::
                                                                                                 Integer)
                                                                                              v1)
                                                                                           (coe v2))
                                                                                        (coe
                                                                                           C_ξ'45''183''8321'_290
                                                                                           (coe
                                                                                              C_β'45''183''45'builtin_282))
                                                                                 1 -> coe
                                                                                        C_step_486
                                                                                        (coe
                                                                                           d_reduceBuiltin_250
                                                                                           (0 ::
                                                                                              Integer)
                                                                                           v0)
                                                                                        (coe
                                                                                           C_β'45''183''45'builtin_282)
                                                                                 _ -> let v23
                                                                                            = subInt
                                                                                                (coe
                                                                                                   v22)
                                                                                                (coe
                                                                                                   (2 ::
                                                                                                      Integer)) in
                                                                                      coe
                                                                                        (coe
                                                                                           C_done_488
                                                                                           (coe
                                                                                              C_unsat'8321'_220
                                                                                              v23 v5
                                                                                              v8))
                                                                          _ -> let v23
                                                                                     = subInt
                                                                                         (coe v21)
                                                                                         (coe
                                                                                            (1 ::
                                                                                               Integer)) in
                                                                               coe
                                                                                 (coe
                                                                                    C_step_486
                                                                                    (coe
                                                                                       MAlonzo.Code.Untyped.C_error_46)
                                                                                    (coe
                                                                                       C_E'45''183''45'builtin_312
                                                                                       v23 v22))
                                                                   _ -> MAlonzo.RTE.mazUnreachableError)
                                                  _ -> MAlonzo.RTE.mazUnreachableError)
                                        _ -> MAlonzo.RTE.mazUnreachableError
                                 C_constr_226 v11
                                   -> coe
                                        C_step_486 (coe MAlonzo.Code.Untyped.C_error_46)
                                        (coe C_E'45''183''45'constr_318)
                                 _ -> MAlonzo.RTE.mazUnreachableError
                          C_fail_490
                            -> coe
                                 C_step_486 (coe MAlonzo.Code.Untyped.C_error_46)
                                 (coe C_E'45''183''8322'_334)
                          _ -> MAlonzo.RTE.mazUnreachableError)
                C_fail_490
                  -> coe
                       C_step_486 (coe MAlonzo.Code.Untyped.C_error_46)
                       (coe C_E'45''183''8321'_332)
                _ -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Untyped.C_force_24 v1
        -> let v2 = d_progress_494 (coe v1) in
           coe
             (case coe v2 of
                C_step_486 v4 v5
                  -> coe
                       C_step_486 (coe MAlonzo.Code.Untyped.C_force_24 (coe v4))
                       (coe C_ξ'45'force_294 v5)
                C_done_488 v4
                  -> let v5 = coe du_sat_36 (coe v1) in
                     coe
                       (case coe v5 of
                          C_no'45'builtin_6
                            -> case coe v1 of
                                 MAlonzo.Code.Untyped.C_ƛ_20 v6
                                   -> coe
                                        C_step_486 (coe MAlonzo.Code.Untyped.C_error_46)
                                        (coe C_E'45'force'45'ƛ_304)
                                 MAlonzo.Code.Untyped.C__'183'__22 v6 v7
                                   -> coe
                                        seq (coe v4)
                                        (coe
                                           MAlonzo.Code.Relation.Nullary.Negation.Core.du_contradiction_44
                                           erased)
                                 MAlonzo.Code.Untyped.C_force_24 v6
                                   -> coe
                                        seq (coe v4)
                                        (coe
                                           MAlonzo.Code.Relation.Nullary.Negation.Core.du_contradiction_44
                                           erased)
                                 MAlonzo.Code.Untyped.C_delay_26 v6
                                   -> coe C_step_486 v6 (coe C_β'45'force_284)
                                 MAlonzo.Code.Untyped.C_con_28 v6
                                   -> coe
                                        C_step_486 (coe MAlonzo.Code.Untyped.C_error_46)
                                        (coe C_E'45'force'45'con_306)
                                 MAlonzo.Code.Untyped.C_constr_34 v6 v7
                                   -> coe
                                        C_step_486 (coe MAlonzo.Code.Untyped.C_error_46)
                                        (coe C_E'45'force'45'constr_308)
                                 MAlonzo.Code.Untyped.C_error_46
                                   -> coe C_step_486 v1 (coe C_E'45'force_336)
                                 _ -> MAlonzo.RTE.mazUnreachableError
                          C_want_8 v6 v7
                            -> case coe v6 of
                                 0 -> coe
                                        C_step_486 (coe MAlonzo.Code.Untyped.C_error_46)
                                        (coe C_E'45'force'45'builtin_310 v7)
                                 1 -> case coe v7 of
                                        0 -> coe
                                               C_step_486
                                               (coe d_reduceBuiltin_250 (0 :: Integer) v0)
                                               (coe C_β'45'force'45'builtin_286)
                                        _ -> let v8 = subInt (coe v7) (coe (1 :: Integer)) in
                                             coe
                                               (coe
                                                  C_done_488
                                                  (coe C_unsat'8320''8331''8321'_212 v8 v4))
                                 _ -> let v8 = subInt (coe v6) (coe (2 :: Integer)) in
                                      coe (coe C_done_488 (coe C_unsat'8320'_206 v8 v7 v4))
                          _ -> MAlonzo.RTE.mazUnreachableError)
                C_fail_490
                  -> coe
                       C_step_486 (coe MAlonzo.Code.Untyped.C_error_46)
                       (coe C_E'45'force_336)
                _ -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Untyped.C_delay_26 v1
        -> coe C_done_488 (coe C_delay_186)
      MAlonzo.Code.Untyped.C_con_28 v1 -> coe C_done_488 (coe C_con_194)
      MAlonzo.Code.Untyped.C_constr_34 v1 v2
        -> case coe v2 of
             []
               -> coe
                    C_done_488
                    (coe
                       C_constr_226
                       (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50))
             (:) v3 v4
               -> let v5 = d_progress_494 (coe v3) in
                  coe
                    (case coe v5 of
                       C_step_486 v7 v8
                         -> coe
                              C_step_486
                              (coe
                                 MAlonzo.Code.Untyped.C_constr_34 (coe v1)
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v7) (coe v4)))
                              (coe C_ξ'45'constr'45'head_298 v8)
                       C_done_488 v7
                         -> let v8
                                  = d_progress_494
                                      (coe MAlonzo.Code.Untyped.C_constr_34 (coe v1) (coe v4)) in
                            coe
                              (case coe v8 of
                                 C_step_486 v10 v11
                                   -> case coe v11 of
                                        C_ξ'45'constr'45'head_298 v16
                                          -> case coe v4 of
                                               (:) v17 v18
                                                 -> case coe v10 of
                                                      MAlonzo.Code.Untyped.C_constr_34 v19 v20
                                                        -> case coe v20 of
                                                             (:) v21 v22
                                                               -> coe
                                                                    C_step_486
                                                                    (coe
                                                                       MAlonzo.Code.Untyped.C_constr_34
                                                                       (coe v1)
                                                                       (coe
                                                                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                          (coe v3)
                                                                          (coe
                                                                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                             (coe v21) (coe v18))))
                                                                    (coe
                                                                       C_ξ'45'constr'45'tail_300
                                                                       (coe
                                                                          C_ξ'45'constr'45'head_298
                                                                          v16))
                                                             _ -> MAlonzo.RTE.mazUnreachableError
                                                      _ -> MAlonzo.RTE.mazUnreachableError
                                               _ -> MAlonzo.RTE.mazUnreachableError
                                        C_ξ'45'constr'45'tail_300 v16
                                          -> case coe v4 of
                                               (:) v17 v18
                                                 -> case coe v10 of
                                                      MAlonzo.Code.Untyped.C_constr_34 v19 v20
                                                        -> case coe v20 of
                                                             (:) v21 v22
                                                               -> coe
                                                                    C_step_486
                                                                    (coe
                                                                       MAlonzo.Code.Untyped.C_constr_34
                                                                       (coe v1)
                                                                       (coe
                                                                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                          (coe v3)
                                                                          (coe
                                                                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                             (coe v17) (coe v22))))
                                                                    (coe
                                                                       C_ξ'45'constr'45'tail_300
                                                                       (coe
                                                                          C_ξ'45'constr'45'tail_300
                                                                          v16))
                                                             _ -> MAlonzo.RTE.mazUnreachableError
                                                      _ -> MAlonzo.RTE.mazUnreachableError
                                               _ -> MAlonzo.RTE.mazUnreachableError
                                        C_E'45'constr'45'head_338
                                          -> coe
                                               C_step_486 (coe MAlonzo.Code.Untyped.C_error_46)
                                               (coe
                                                  C_E'45'constr'45'tail_340
                                                  (coe C_E'45'constr'45'head_338))
                                        C_E'45'constr'45'tail_340 v15
                                          -> coe
                                               C_step_486 (coe MAlonzo.Code.Untyped.C_error_46)
                                               (coe
                                                  C_E'45'constr'45'tail_340
                                                  (coe C_E'45'constr'45'tail_340 v15))
                                        _ -> MAlonzo.RTE.mazUnreachableError
                                 C_done_488 v10
                                   -> coe
                                        C_done_488
                                        (coe
                                           C_constr_226
                                           (coe
                                              MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                                              v7 (coe du_value'45'constr'45'recurse_232 (coe v10))))
                                 _ -> MAlonzo.RTE.mazUnreachableError)
                       C_fail_490
                         -> coe
                              C_step_486 (coe MAlonzo.Code.Untyped.C_error_46)
                              (coe C_E'45'constr'45'head_338)
                       _ -> MAlonzo.RTE.mazUnreachableError)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Untyped.C_case_40 v1 v2
        -> case coe v1 of
             MAlonzo.Code.Untyped.C_ƛ_20 v3
               -> coe
                    C_step_486 (coe MAlonzo.Code.Untyped.C_error_46)
                    (coe C_E'45'case'45'ƛ_320)
             MAlonzo.Code.Untyped.C__'183'__22 v3 v4
               -> let v5 = d_progress_494 (coe v3) in
                  coe
                    (case coe v5 of
                       C_step_486 v7 v8
                         -> let v9
                                  = coe MAlonzo.Code.Untyped.C__'183'__22 (coe v7) (coe v4) in
                            coe
                              (let v10 = coe C_ξ'45''183''8321'_290 v8 in
                               coe
                                 (coe
                                    C_step_486
                                    (coe MAlonzo.Code.Untyped.C_case_40 (coe v9) (coe v2))
                                    (coe C_ξ'45'case_296 v10)))
                       C_done_488 v7
                         -> let v8 = d_progress_494 (coe v4) in
                            coe
                              (case coe v8 of
                                 C_step_486 v10 v11
                                   -> let v12
                                            = coe
                                                MAlonzo.Code.Untyped.C__'183'__22 (coe v3)
                                                (coe v10) in
                                      coe
                                        (let v13 = coe C_ξ'45''183''8322'_292 v7 v11 in
                                         coe
                                           (coe
                                              C_step_486
                                              (coe
                                                 MAlonzo.Code.Untyped.C_case_40 (coe v12) (coe v2))
                                              (coe C_ξ'45'case_296 v13)))
                                 C_done_488 v10
                                   -> case coe v7 of
                                        C_delay_186
                                          -> let v12 = coe MAlonzo.Code.Untyped.C_error_46 in
                                             coe
                                               (let v13 = coe C_E'45''183''45'delay_316 in
                                                coe
                                                  (coe
                                                     C_step_486
                                                     (coe
                                                        MAlonzo.Code.Untyped.C_case_40 (coe v12)
                                                        (coe v2))
                                                     (coe C_ξ'45'case_296 v13)))
                                        C_ƛ_190
                                          -> case coe v3 of
                                               MAlonzo.Code.Untyped.C_ƛ_20 v12
                                                 -> let v13
                                                          = MAlonzo.Code.Untyped.RenamingSubstitution.d__'91'_'93'_478
                                                              (coe (0 :: Integer)) (coe v12)
                                                              (coe v4) in
                                                    coe
                                                      (let v14 = coe C_β'45''183''45'ƛ_280 v10 in
                                                       coe
                                                         (coe
                                                            C_step_486
                                                            (coe
                                                               MAlonzo.Code.Untyped.C_case_40
                                                               (coe v13) (coe v2))
                                                            (coe C_ξ'45'case_296 v14)))
                                               _ -> MAlonzo.RTE.mazUnreachableError
                                        C_con_194
                                          -> let v12 = coe MAlonzo.Code.Untyped.C_error_46 in
                                             coe
                                               (let v13 = coe C_E'45''183''45'con_314 in
                                                coe
                                                  (coe
                                                     C_step_486
                                                     (coe
                                                        MAlonzo.Code.Untyped.C_case_40 (coe v12)
                                                        (coe v2))
                                                     (coe C_ξ'45'case_296 v13)))
                                        C_builtin_198
                                          -> case coe v3 of
                                               MAlonzo.Code.Untyped.C_builtin_44 v12
                                                 -> let v13
                                                          = addInt
                                                              (coe (1 :: Integer))
                                                              (coe
                                                                 MAlonzo.Code.Data.List.Base.du_foldr_216
                                                                 (let v13
                                                                        = \ v13 ->
                                                                            addInt
                                                                              (coe (1 :: Integer))
                                                                              (coe v13) in
                                                                  coe (coe (\ v14 -> v13)))
                                                                 (coe (0 :: Integer))
                                                                 (coe
                                                                    MAlonzo.Code.Data.List.NonEmpty.Base.d_tail_32
                                                                    (coe
                                                                       MAlonzo.Code.Builtin.Signature.d_args_88
                                                                       (coe
                                                                          MAlonzo.Code.Builtin.d_signature_322
                                                                          (coe v12))))) in
                                                    coe
                                                      (let v14
                                                             = addInt
                                                                 (coe
                                                                    MAlonzo.Code.Builtin.Signature.d_fv'9839'_86
                                                                    (coe
                                                                       MAlonzo.Code.Builtin.d_signature_322
                                                                       (coe v12)))
                                                                 (coe
                                                                    MAlonzo.Code.Builtin.Signature.d_fv'8902'_84
                                                                    (coe
                                                                       MAlonzo.Code.Builtin.d_signature_322
                                                                       (coe v12))) in
                                                       coe
                                                         (case coe v14 of
                                                            0 -> case coe v13 of
                                                                   1 -> let v15
                                                                              = coe
                                                                                  d_reduceBuiltin_250
                                                                                  (0 :: Integer)
                                                                                  v1 in
                                                                        coe
                                                                          (let v16
                                                                                 = coe
                                                                                     C_β'45''183''45'builtin_282 in
                                                                           coe
                                                                             (coe
                                                                                C_step_486
                                                                                (coe
                                                                                   MAlonzo.Code.Untyped.C_case_40
                                                                                   (coe v15)
                                                                                   (coe v2))
                                                                                (coe
                                                                                   C_ξ'45'case_296
                                                                                   v16)))
                                                                   _ -> let v15
                                                                              = subInt
                                                                                  (coe v13)
                                                                                  (coe
                                                                                     (2 ::
                                                                                        Integer)) in
                                                                        coe
                                                                          (coe
                                                                             C_step_486
                                                                             (coe
                                                                                MAlonzo.Code.Untyped.C_error_46)
                                                                             (coe
                                                                                C_E'45'case'45'unsat'8321'_330
                                                                                v15))
                                                            _ -> let v15
                                                                       = subInt
                                                                           (coe v14)
                                                                           (coe (1 :: Integer)) in
                                                                 coe
                                                                   (let v16
                                                                          = coe
                                                                              MAlonzo.Code.Untyped.C_error_46 in
                                                                    coe
                                                                      (let v17
                                                                             = coe
                                                                                 C_E'45''183''45'builtin_312
                                                                                 v15 v13 in
                                                                       coe
                                                                         (coe
                                                                            C_step_486
                                                                            (coe
                                                                               MAlonzo.Code.Untyped.C_case_40
                                                                               (coe v16) (coe v2))
                                                                            (coe
                                                                               C_ξ'45'case_296
                                                                               v17))))))
                                               _ -> MAlonzo.RTE.mazUnreachableError
                                        C_unsat'8320'_206 v12 v13 v15
                                          -> let v16 = coe MAlonzo.Code.Untyped.C_error_46 in
                                             coe
                                               (let v17 = coe C_E'45''183''45'builtin_312 v12 v13 in
                                                coe
                                                  (coe
                                                     C_step_486
                                                     (coe
                                                        MAlonzo.Code.Untyped.C_case_40 (coe v16)
                                                        (coe v2))
                                                     (coe C_ξ'45'case_296 v17)))
                                        C_unsat'8320''8331''8321'_212 v12 v14
                                          -> case coe v3 of
                                               MAlonzo.Code.Untyped.C_force_24 v15
                                                 -> let v16 = coe du_sat_36 (coe v15) in
                                                    coe
                                                      (case coe v16 of
                                                         C_no'45'builtin_6
                                                           -> case coe v16 of
                                                                C_no'45'builtin_6
                                                                  -> let v17
                                                                           = coe
                                                                               MAlonzo.Code.Relation.Nullary.Negation.Core.du_contradiction_44
                                                                               erased in
                                                                     coe
                                                                       (case coe v17 of
                                                                          C_step_486 v19 v20
                                                                            -> coe
                                                                                 C_step_486
                                                                                 (coe
                                                                                    MAlonzo.Code.Untyped.C_case_40
                                                                                    (coe v19)
                                                                                    (coe v2))
                                                                                 (coe
                                                                                    C_ξ'45'case_296
                                                                                    v20)
                                                                          C_done_488 v19
                                                                            -> case coe v19 of
                                                                                 C_unsat'8321'_220 v22 v24 v25
                                                                                   -> coe
                                                                                        C_step_486
                                                                                        (coe
                                                                                           MAlonzo.Code.Untyped.C_error_46)
                                                                                        (coe
                                                                                           C_E'45'case'45'unsat'8321'_330
                                                                                           v22)
                                                                                 _ -> MAlonzo.RTE.mazUnreachableError
                                                                          _ -> MAlonzo.RTE.mazUnreachableError)
                                                                C_want_8 v17 v18
                                                                  -> case coe v17 of
                                                                       0 -> case coe v18 of
                                                                              0 -> let v19
                                                                                         = coe
                                                                                             MAlonzo.Code.Untyped.C__'183'__22
                                                                                             (coe
                                                                                                d_reduceBuiltin_250
                                                                                                (0 ::
                                                                                                   Integer)
                                                                                                v3)
                                                                                             (coe
                                                                                                v4) in
                                                                                   coe
                                                                                     (let v20
                                                                                            = coe
                                                                                                C_ξ'45''183''8321'_290
                                                                                                (coe
                                                                                                   C_β'45'force'45'builtin_286) in
                                                                                      coe
                                                                                        (coe
                                                                                           C_step_486
                                                                                           (coe
                                                                                              MAlonzo.Code.Untyped.C_case_40
                                                                                              (coe
                                                                                                 v19)
                                                                                              (coe
                                                                                                 v2))
                                                                                           (coe
                                                                                              C_ξ'45'case_296
                                                                                              v20)))
                                                                              1 -> let v19
                                                                                         = coe
                                                                                             d_reduceBuiltin_250
                                                                                             (0 ::
                                                                                                Integer)
                                                                                             v1 in
                                                                                   coe
                                                                                     (let v20
                                                                                            = coe
                                                                                                C_β'45''183''45'builtin_282 in
                                                                                      coe
                                                                                        (coe
                                                                                           C_step_486
                                                                                           (coe
                                                                                              MAlonzo.Code.Untyped.C_case_40
                                                                                              (coe
                                                                                                 v19)
                                                                                              (coe
                                                                                                 v2))
                                                                                           (coe
                                                                                              C_ξ'45'case_296
                                                                                              v20)))
                                                                              _ -> let v19
                                                                                         = subInt
                                                                                             (coe
                                                                                                v18)
                                                                                             (coe
                                                                                                (2 ::
                                                                                                   Integer)) in
                                                                                   coe
                                                                                     (coe
                                                                                        C_step_486
                                                                                        (coe
                                                                                           MAlonzo.Code.Untyped.C_error_46)
                                                                                        (coe
                                                                                           C_E'45'case'45'unsat'8321'_330
                                                                                           v19))
                                                                       _ -> let v19
                                                                                  = subInt
                                                                                      (coe v17)
                                                                                      (coe
                                                                                         (1 ::
                                                                                            Integer)) in
                                                                            coe
                                                                              (let v20
                                                                                     = coe
                                                                                         MAlonzo.Code.Untyped.C_error_46 in
                                                                               coe
                                                                                 (let v21
                                                                                        = coe
                                                                                            C_E'45''183''45'builtin_312
                                                                                            v19
                                                                                            v18 in
                                                                                  coe
                                                                                    (coe
                                                                                       C_step_486
                                                                                       (coe
                                                                                          MAlonzo.Code.Untyped.C_case_40
                                                                                          (coe v20)
                                                                                          (coe v2))
                                                                                       (coe
                                                                                          C_ξ'45'case_296
                                                                                          v21))))
                                                                _ -> MAlonzo.RTE.mazUnreachableError
                                                         C_want_8 v17 v18
                                                           -> case coe v17 of
                                                                0 -> let v19
                                                                           = seq
                                                                               (coe v18)
                                                                               (coe
                                                                                  d_interleave'45'error_32
                                                                                  erased) in
                                                                     coe
                                                                       (case coe v19 of
                                                                          C_no'45'builtin_6
                                                                            -> let v20
                                                                                     = coe
                                                                                         MAlonzo.Code.Relation.Nullary.Negation.Core.du_contradiction_44
                                                                                         erased in
                                                                               coe
                                                                                 (case coe v20 of
                                                                                    C_step_486 v22 v23
                                                                                      -> coe
                                                                                           C_step_486
                                                                                           (coe
                                                                                              MAlonzo.Code.Untyped.C_case_40
                                                                                              (coe
                                                                                                 v22)
                                                                                              (coe
                                                                                                 v2))
                                                                                           (coe
                                                                                              C_ξ'45'case_296
                                                                                              v23)
                                                                                    C_done_488 v22
                                                                                      -> case coe
                                                                                                v22 of
                                                                                           C_unsat'8321'_220 v25 v27 v28
                                                                                             -> coe
                                                                                                  C_step_486
                                                                                                  (coe
                                                                                                     MAlonzo.Code.Untyped.C_error_46)
                                                                                                  (coe
                                                                                                     C_E'45'case'45'unsat'8321'_330
                                                                                                     v25)
                                                                                           _ -> MAlonzo.RTE.mazUnreachableError
                                                                                    _ -> MAlonzo.RTE.mazUnreachableError)
                                                                          C_want_8 v20 v21
                                                                            -> case coe v20 of
                                                                                 0 -> case coe
                                                                                             v21 of
                                                                                        0 -> let v22
                                                                                                   = coe
                                                                                                       MAlonzo.Code.Untyped.C__'183'__22
                                                                                                       (coe
                                                                                                          d_reduceBuiltin_250
                                                                                                          (0 ::
                                                                                                             Integer)
                                                                                                          v3)
                                                                                                       (coe
                                                                                                          v4) in
                                                                                             coe
                                                                                               (let v23
                                                                                                      = coe
                                                                                                          C_ξ'45''183''8321'_290
                                                                                                          (coe
                                                                                                             C_β'45'force'45'builtin_286) in
                                                                                                coe
                                                                                                  (coe
                                                                                                     C_step_486
                                                                                                     (coe
                                                                                                        MAlonzo.Code.Untyped.C_case_40
                                                                                                        (coe
                                                                                                           v22)
                                                                                                        (coe
                                                                                                           v2))
                                                                                                     (coe
                                                                                                        C_ξ'45'case_296
                                                                                                        v23)))
                                                                                        1 -> let v22
                                                                                                   = coe
                                                                                                       d_reduceBuiltin_250
                                                                                                       (0 ::
                                                                                                          Integer)
                                                                                                       v1 in
                                                                                             coe
                                                                                               (let v23
                                                                                                      = coe
                                                                                                          C_β'45''183''45'builtin_282 in
                                                                                                coe
                                                                                                  (coe
                                                                                                     C_step_486
                                                                                                     (coe
                                                                                                        MAlonzo.Code.Untyped.C_case_40
                                                                                                        (coe
                                                                                                           v22)
                                                                                                        (coe
                                                                                                           v2))
                                                                                                     (coe
                                                                                                        C_ξ'45'case_296
                                                                                                        v23)))
                                                                                        _ -> let v22
                                                                                                   = subInt
                                                                                                       (coe
                                                                                                          v21)
                                                                                                       (coe
                                                                                                          (2 ::
                                                                                                             Integer)) in
                                                                                             coe
                                                                                               (coe
                                                                                                  C_step_486
                                                                                                  (coe
                                                                                                     MAlonzo.Code.Untyped.C_error_46)
                                                                                                  (coe
                                                                                                     C_E'45'case'45'unsat'8321'_330
                                                                                                     v22))
                                                                                 _ -> let v22
                                                                                            = subInt
                                                                                                (coe
                                                                                                   v20)
                                                                                                (coe
                                                                                                   (1 ::
                                                                                                      Integer)) in
                                                                                      coe
                                                                                        (let v23
                                                                                               = coe
                                                                                                   MAlonzo.Code.Untyped.C_error_46 in
                                                                                         coe
                                                                                           (let v24
                                                                                                  = coe
                                                                                                      C_E'45''183''45'builtin_312
                                                                                                      v22
                                                                                                      v21 in
                                                                                            coe
                                                                                              (coe
                                                                                                 C_step_486
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Untyped.C_case_40
                                                                                                    (coe
                                                                                                       v23)
                                                                                                    (coe
                                                                                                       v2))
                                                                                                 (coe
                                                                                                    C_ξ'45'case_296
                                                                                                    v24))))
                                                                          _ -> MAlonzo.RTE.mazUnreachableError)
                                                                1 -> case coe v18 of
                                                                       0 -> let v19
                                                                                  = coe
                                                                                      MAlonzo.Code.Untyped.C__'183'__22
                                                                                      (coe
                                                                                         d_reduceBuiltin_250
                                                                                         (0 ::
                                                                                            Integer)
                                                                                         v3)
                                                                                      (coe v4) in
                                                                            coe
                                                                              (let v20
                                                                                     = coe
                                                                                         C_ξ'45''183''8321'_290
                                                                                         (coe
                                                                                            C_β'45'force'45'builtin_286) in
                                                                               coe
                                                                                 (coe
                                                                                    C_step_486
                                                                                    (coe
                                                                                       MAlonzo.Code.Untyped.C_case_40
                                                                                       (coe v19)
                                                                                       (coe v2))
                                                                                    (coe
                                                                                       C_ξ'45'case_296
                                                                                       v20)))
                                                                       1 -> let v19
                                                                                  = coe
                                                                                      d_reduceBuiltin_250
                                                                                      (0 :: Integer)
                                                                                      v1 in
                                                                            coe
                                                                              (let v20
                                                                                     = coe
                                                                                         C_β'45''183''45'builtin_282 in
                                                                               coe
                                                                                 (coe
                                                                                    C_step_486
                                                                                    (coe
                                                                                       MAlonzo.Code.Untyped.C_case_40
                                                                                       (coe v19)
                                                                                       (coe v2))
                                                                                    (coe
                                                                                       C_ξ'45'case_296
                                                                                       v20)))
                                                                       _ -> let v19
                                                                                  = subInt
                                                                                      (coe v18)
                                                                                      (coe
                                                                                         (2 ::
                                                                                            Integer)) in
                                                                            coe
                                                                              (coe
                                                                                 C_step_486
                                                                                 (coe
                                                                                    MAlonzo.Code.Untyped.C_error_46)
                                                                                 (coe
                                                                                    C_E'45'case'45'unsat'8321'_330
                                                                                    v19))
                                                                _ -> let v19
                                                                           = subInt
                                                                               (coe v17)
                                                                               (coe
                                                                                  (2 :: Integer)) in
                                                                     coe
                                                                       (let v20
                                                                              = coe
                                                                                  MAlonzo.Code.Untyped.C_error_46 in
                                                                        coe
                                                                          (let v21
                                                                                 = coe
                                                                                     C_E'45''183''45'builtin_312
                                                                                     v19 v18 in
                                                                           coe
                                                                             (coe
                                                                                C_step_486
                                                                                (coe
                                                                                   MAlonzo.Code.Untyped.C_case_40
                                                                                   (coe v20)
                                                                                   (coe v2))
                                                                                (coe
                                                                                   C_ξ'45'case_296
                                                                                   v21))))
                                                         _ -> MAlonzo.RTE.mazUnreachableError)
                                               _ -> MAlonzo.RTE.mazUnreachableError
                                        C_unsat'8321'_220 v13 v15 v16
                                          -> case coe v3 of
                                               MAlonzo.Code.Untyped.C__'183'__22 v17 v18
                                                 -> let v19 = coe du_sat_36 (coe v17) in
                                                    coe
                                                      (case coe v19 of
                                                         C_no'45'builtin_6
                                                           -> case coe v19 of
                                                                C_no'45'builtin_6
                                                                  -> let v20
                                                                           = coe
                                                                               MAlonzo.Code.Relation.Nullary.Negation.Core.du_contradiction_44
                                                                               erased in
                                                                     coe
                                                                       (case coe v20 of
                                                                          C_step_486 v22 v23
                                                                            -> coe
                                                                                 C_step_486
                                                                                 (coe
                                                                                    MAlonzo.Code.Untyped.C_case_40
                                                                                    (coe v22)
                                                                                    (coe v2))
                                                                                 (coe
                                                                                    C_ξ'45'case_296
                                                                                    v23)
                                                                          C_done_488 v22
                                                                            -> case coe v22 of
                                                                                 C_unsat'8321'_220 v25 v27 v28
                                                                                   -> coe
                                                                                        C_step_486
                                                                                        (coe
                                                                                           MAlonzo.Code.Untyped.C_error_46)
                                                                                        (coe
                                                                                           C_E'45'case'45'unsat'8321'_330
                                                                                           v25)
                                                                                 _ -> MAlonzo.RTE.mazUnreachableError
                                                                          _ -> MAlonzo.RTE.mazUnreachableError)
                                                                C_want_8 v20 v21
                                                                  -> case coe v20 of
                                                                       0 -> case coe v21 of
                                                                              0 -> let v22
                                                                                         = coe
                                                                                             MAlonzo.Code.Untyped.C__'183'__22
                                                                                             (coe
                                                                                                d_reduceBuiltin_250
                                                                                                (0 ::
                                                                                                   Integer)
                                                                                                v3)
                                                                                             (coe
                                                                                                v4) in
                                                                                   coe
                                                                                     (let v23
                                                                                            = coe
                                                                                                C_ξ'45''183''8321'_290
                                                                                                (coe
                                                                                                   C_β'45''183''45'builtin_282) in
                                                                                      coe
                                                                                        (coe
                                                                                           C_step_486
                                                                                           (coe
                                                                                              MAlonzo.Code.Untyped.C_case_40
                                                                                              (coe
                                                                                                 v22)
                                                                                              (coe
                                                                                                 v2))
                                                                                           (coe
                                                                                              C_ξ'45'case_296
                                                                                              v23)))
                                                                              1 -> let v22
                                                                                         = coe
                                                                                             d_reduceBuiltin_250
                                                                                             (0 ::
                                                                                                Integer)
                                                                                             v1 in
                                                                                   coe
                                                                                     (let v23
                                                                                            = coe
                                                                                                C_β'45''183''45'builtin_282 in
                                                                                      coe
                                                                                        (coe
                                                                                           C_step_486
                                                                                           (coe
                                                                                              MAlonzo.Code.Untyped.C_case_40
                                                                                              (coe
                                                                                                 v22)
                                                                                              (coe
                                                                                                 v2))
                                                                                           (coe
                                                                                              C_ξ'45'case_296
                                                                                              v23)))
                                                                              _ -> let v22
                                                                                         = subInt
                                                                                             (coe
                                                                                                v21)
                                                                                             (coe
                                                                                                (2 ::
                                                                                                   Integer)) in
                                                                                   coe
                                                                                     (coe
                                                                                        C_step_486
                                                                                        (coe
                                                                                           MAlonzo.Code.Untyped.C_error_46)
                                                                                        (coe
                                                                                           C_E'45'case'45'unsat'8321'_330
                                                                                           v22))
                                                                       _ -> let v22
                                                                                  = subInt
                                                                                      (coe v20)
                                                                                      (coe
                                                                                         (1 ::
                                                                                            Integer)) in
                                                                            coe
                                                                              (let v23
                                                                                     = coe
                                                                                         MAlonzo.Code.Untyped.C_error_46 in
                                                                               coe
                                                                                 (let v24
                                                                                        = coe
                                                                                            C_E'45''183''45'builtin_312
                                                                                            v22
                                                                                            v21 in
                                                                                  coe
                                                                                    (coe
                                                                                       C_step_486
                                                                                       (coe
                                                                                          MAlonzo.Code.Untyped.C_case_40
                                                                                          (coe v23)
                                                                                          (coe v2))
                                                                                       (coe
                                                                                          C_ξ'45'case_296
                                                                                          v24))))
                                                                _ -> MAlonzo.RTE.mazUnreachableError
                                                         C_want_8 v20 v21
                                                           -> case coe v20 of
                                                                0 -> case coe v21 of
                                                                       0 -> let v22
                                                                                  = 0 :: Integer in
                                                                            coe
                                                                              (let v23
                                                                                     = 0 ::
                                                                                         Integer in
                                                                               coe
                                                                                 (case coe v22 of
                                                                                    0 -> case coe
                                                                                                v23 of
                                                                                           0 -> let v24
                                                                                                      = coe
                                                                                                          MAlonzo.Code.Untyped.C__'183'__22
                                                                                                          (coe
                                                                                                             d_reduceBuiltin_250
                                                                                                             (0 ::
                                                                                                                Integer)
                                                                                                             v3)
                                                                                                          (coe
                                                                                                             v4) in
                                                                                                coe
                                                                                                  (let v25
                                                                                                         = coe
                                                                                                             C_ξ'45''183''8321'_290
                                                                                                             (coe
                                                                                                                C_β'45''183''45'builtin_282) in
                                                                                                   coe
                                                                                                     (coe
                                                                                                        C_step_486
                                                                                                        (coe
                                                                                                           MAlonzo.Code.Untyped.C_case_40
                                                                                                           (coe
                                                                                                              v24)
                                                                                                           (coe
                                                                                                              v2))
                                                                                                        (coe
                                                                                                           C_ξ'45'case_296
                                                                                                           v25)))
                                                                                           1 -> let v24
                                                                                                      = coe
                                                                                                          d_reduceBuiltin_250
                                                                                                          (1 ::
                                                                                                             Integer)
                                                                                                          v1 in
                                                                                                coe
                                                                                                  (let v25
                                                                                                         = coe
                                                                                                             C_β'45''183''45'builtin_282 in
                                                                                                   coe
                                                                                                     (coe
                                                                                                        C_step_486
                                                                                                        (coe
                                                                                                           MAlonzo.Code.Untyped.C_case_40
                                                                                                           (coe
                                                                                                              v24)
                                                                                                           (coe
                                                                                                              v2))
                                                                                                        (coe
                                                                                                           C_ξ'45'case_296
                                                                                                           v25)))
                                                                                           _ -> let v24
                                                                                                      = -2 ::
                                                                                                          Integer in
                                                                                                coe
                                                                                                  (coe
                                                                                                     C_step_486
                                                                                                     (coe
                                                                                                        MAlonzo.Code.Untyped.C_error_46)
                                                                                                     (coe
                                                                                                        C_E'45'case'45'unsat'8321'_330
                                                                                                        v24))
                                                                                    _ -> let v24
                                                                                               = -1 ::
                                                                                                   Integer in
                                                                                         coe
                                                                                           (let v25
                                                                                                  = coe
                                                                                                      MAlonzo.Code.Untyped.C_error_46 in
                                                                                            coe
                                                                                              (let v26
                                                                                                     = coe
                                                                                                         C_E'45''183''45'builtin_312
                                                                                                         v24
                                                                                                         v23 in
                                                                                               coe
                                                                                                 (coe
                                                                                                    C_step_486
                                                                                                    (coe
                                                                                                       MAlonzo.Code.Untyped.C_case_40
                                                                                                       (coe
                                                                                                          v25)
                                                                                                       (coe
                                                                                                          v2))
                                                                                                    (coe
                                                                                                       C_ξ'45'case_296
                                                                                                       v26))))))
                                                                       _ -> let v22
                                                                                  = subInt
                                                                                      (coe v21)
                                                                                      (coe
                                                                                         (1 ::
                                                                                            Integer)) in
                                                                            coe
                                                                              (let v23
                                                                                     = 0 ::
                                                                                         Integer in
                                                                               coe
                                                                                 (case coe v23 of
                                                                                    0 -> case coe
                                                                                                v21 of
                                                                                           1 -> let v24
                                                                                                      = coe
                                                                                                          MAlonzo.Code.Untyped.C__'183'__22
                                                                                                          (coe
                                                                                                             d_reduceBuiltin_250
                                                                                                             (0 ::
                                                                                                                Integer)
                                                                                                             v3)
                                                                                                          (coe
                                                                                                             v4) in
                                                                                                coe
                                                                                                  (let v25
                                                                                                         = coe
                                                                                                             C_ξ'45''183''8321'_290
                                                                                                             (coe
                                                                                                                C_β'45''183''45'builtin_282) in
                                                                                                   coe
                                                                                                     (coe
                                                                                                        C_step_486
                                                                                                        (coe
                                                                                                           MAlonzo.Code.Untyped.C_case_40
                                                                                                           (coe
                                                                                                              v24)
                                                                                                           (coe
                                                                                                              v2))
                                                                                                        (coe
                                                                                                           C_ξ'45'case_296
                                                                                                           v25)))
                                                                                           2 -> let v24
                                                                                                      = coe
                                                                                                          d_reduceBuiltin_250
                                                                                                          (0 ::
                                                                                                             Integer)
                                                                                                          v1 in
                                                                                                coe
                                                                                                  (let v25
                                                                                                         = coe
                                                                                                             C_β'45''183''45'builtin_282 in
                                                                                                   coe
                                                                                                     (coe
                                                                                                        C_step_486
                                                                                                        (coe
                                                                                                           MAlonzo.Code.Untyped.C_case_40
                                                                                                           (coe
                                                                                                              v24)
                                                                                                           (coe
                                                                                                              v2))
                                                                                                        (coe
                                                                                                           C_ξ'45'case_296
                                                                                                           v25)))
                                                                                           _ -> let v24
                                                                                                      = subInt
                                                                                                          (coe
                                                                                                             v21)
                                                                                                          (coe
                                                                                                             (3 ::
                                                                                                                Integer)) in
                                                                                                coe
                                                                                                  (coe
                                                                                                     C_step_486
                                                                                                     (coe
                                                                                                        MAlonzo.Code.Untyped.C_error_46)
                                                                                                     (coe
                                                                                                        C_E'45'case'45'unsat'8321'_330
                                                                                                        v24))
                                                                                    _ -> let v24
                                                                                               = -1 ::
                                                                                                   Integer in
                                                                                         coe
                                                                                           (let v25
                                                                                                  = coe
                                                                                                      MAlonzo.Code.Untyped.C_error_46 in
                                                                                            coe
                                                                                              (let v26
                                                                                                     = coe
                                                                                                         C_E'45''183''45'builtin_312
                                                                                                         v24
                                                                                                         v22 in
                                                                                               coe
                                                                                                 (coe
                                                                                                    C_step_486
                                                                                                    (coe
                                                                                                       MAlonzo.Code.Untyped.C_case_40
                                                                                                       (coe
                                                                                                          v25)
                                                                                                       (coe
                                                                                                          v2))
                                                                                                    (coe
                                                                                                       C_ξ'45'case_296
                                                                                                       v26))))))
                                                                _ -> let v22
                                                                           = coe
                                                                               d_interleave'45'error_32
                                                                               erased in
                                                                     coe
                                                                       (case coe v22 of
                                                                          C_no'45'builtin_6
                                                                            -> let v23
                                                                                     = coe
                                                                                         MAlonzo.Code.Relation.Nullary.Negation.Core.du_contradiction_44
                                                                                         erased in
                                                                               coe
                                                                                 (case coe v23 of
                                                                                    C_step_486 v25 v26
                                                                                      -> coe
                                                                                           C_step_486
                                                                                           (coe
                                                                                              MAlonzo.Code.Untyped.C_case_40
                                                                                              (coe
                                                                                                 v25)
                                                                                              (coe
                                                                                                 v2))
                                                                                           (coe
                                                                                              C_ξ'45'case_296
                                                                                              v26)
                                                                                    C_done_488 v25
                                                                                      -> case coe
                                                                                                v25 of
                                                                                           C_unsat'8321'_220 v28 v30 v31
                                                                                             -> coe
                                                                                                  C_step_486
                                                                                                  (coe
                                                                                                     MAlonzo.Code.Untyped.C_error_46)
                                                                                                  (coe
                                                                                                     C_E'45'case'45'unsat'8321'_330
                                                                                                     v28)
                                                                                           _ -> MAlonzo.RTE.mazUnreachableError
                                                                                    _ -> MAlonzo.RTE.mazUnreachableError)
                                                                          C_want_8 v23 v24
                                                                            -> case coe v23 of
                                                                                 0 -> case coe
                                                                                             v24 of
                                                                                        0 -> let v25
                                                                                                   = coe
                                                                                                       MAlonzo.Code.Untyped.C__'183'__22
                                                                                                       (coe
                                                                                                          d_reduceBuiltin_250
                                                                                                          (0 ::
                                                                                                             Integer)
                                                                                                          v3)
                                                                                                       (coe
                                                                                                          v4) in
                                                                                             coe
                                                                                               (let v26
                                                                                                      = coe
                                                                                                          C_ξ'45''183''8321'_290
                                                                                                          (coe
                                                                                                             C_β'45''183''45'builtin_282) in
                                                                                                coe
                                                                                                  (coe
                                                                                                     C_step_486
                                                                                                     (coe
                                                                                                        MAlonzo.Code.Untyped.C_case_40
                                                                                                        (coe
                                                                                                           v25)
                                                                                                        (coe
                                                                                                           v2))
                                                                                                     (coe
                                                                                                        C_ξ'45'case_296
                                                                                                        v26)))
                                                                                        1 -> let v25
                                                                                                   = coe
                                                                                                       d_reduceBuiltin_250
                                                                                                       (0 ::
                                                                                                          Integer)
                                                                                                       v1 in
                                                                                             coe
                                                                                               (let v26
                                                                                                      = coe
                                                                                                          C_β'45''183''45'builtin_282 in
                                                                                                coe
                                                                                                  (coe
                                                                                                     C_step_486
                                                                                                     (coe
                                                                                                        MAlonzo.Code.Untyped.C_case_40
                                                                                                        (coe
                                                                                                           v25)
                                                                                                        (coe
                                                                                                           v2))
                                                                                                     (coe
                                                                                                        C_ξ'45'case_296
                                                                                                        v26)))
                                                                                        _ -> let v25
                                                                                                   = subInt
                                                                                                       (coe
                                                                                                          v24)
                                                                                                       (coe
                                                                                                          (2 ::
                                                                                                             Integer)) in
                                                                                             coe
                                                                                               (coe
                                                                                                  C_step_486
                                                                                                  (coe
                                                                                                     MAlonzo.Code.Untyped.C_error_46)
                                                                                                  (coe
                                                                                                     C_E'45'case'45'unsat'8321'_330
                                                                                                     v25))
                                                                                 _ -> let v25
                                                                                            = subInt
                                                                                                (coe
                                                                                                   v23)
                                                                                                (coe
                                                                                                   (1 ::
                                                                                                      Integer)) in
                                                                                      coe
                                                                                        (let v26
                                                                                               = coe
                                                                                                   MAlonzo.Code.Untyped.C_error_46 in
                                                                                         coe
                                                                                           (let v27
                                                                                                  = coe
                                                                                                      C_E'45''183''45'builtin_312
                                                                                                      v25
                                                                                                      v24 in
                                                                                            coe
                                                                                              (coe
                                                                                                 C_step_486
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Untyped.C_case_40
                                                                                                    (coe
                                                                                                       v26)
                                                                                                    (coe
                                                                                                       v2))
                                                                                                 (coe
                                                                                                    C_ξ'45'case_296
                                                                                                    v27))))
                                                                          _ -> MAlonzo.RTE.mazUnreachableError)
                                                         _ -> MAlonzo.RTE.mazUnreachableError)
                                               _ -> MAlonzo.RTE.mazUnreachableError
                                        C_constr_226 v13
                                          -> let v14 = coe MAlonzo.Code.Untyped.C_error_46 in
                                             coe
                                               (let v15 = coe C_E'45''183''45'constr_318 in
                                                coe
                                                  (coe
                                                     C_step_486
                                                     (coe
                                                        MAlonzo.Code.Untyped.C_case_40 (coe v14)
                                                        (coe v2))
                                                     (coe C_ξ'45'case_296 v15)))
                                        _ -> MAlonzo.RTE.mazUnreachableError
                                 C_fail_490
                                   -> let v9 = coe MAlonzo.Code.Untyped.C_error_46 in
                                      coe
                                        (let v10 = coe C_E'45''183''8322'_334 in
                                         coe
                                           (coe
                                              C_step_486
                                              (coe MAlonzo.Code.Untyped.C_case_40 (coe v9) (coe v2))
                                              (coe C_ξ'45'case_296 v10)))
                                 _ -> MAlonzo.RTE.mazUnreachableError)
                       C_fail_490
                         -> let v6 = coe MAlonzo.Code.Untyped.C_error_46 in
                            coe
                              (let v7 = coe C_E'45''183''8321'_332 in
                               coe
                                 (coe
                                    C_step_486
                                    (coe MAlonzo.Code.Untyped.C_case_40 (coe v6) (coe v2))
                                    (coe C_ξ'45'case_296 v7)))
                       _ -> MAlonzo.RTE.mazUnreachableError)
             MAlonzo.Code.Untyped.C_force_24 v3
               -> let v4 = d_progress_494 (coe v3) in
                  coe
                    (case coe v4 of
                       C_step_486 v6 v7
                         -> let v8 = coe MAlonzo.Code.Untyped.C_force_24 (coe v6) in
                            coe
                              (let v9 = coe C_ξ'45'force_294 v7 in
                               coe
                                 (coe
                                    C_step_486
                                    (coe MAlonzo.Code.Untyped.C_case_40 (coe v8) (coe v2))
                                    (coe C_ξ'45'case_296 v9)))
                       C_done_488 v6
                         -> let v7 = coe du_sat_36 (coe v3) in
                            coe
                              (case coe v7 of
                                 C_no'45'builtin_6
                                   -> case coe v3 of
                                        MAlonzo.Code.Untyped.C_ƛ_20 v8
                                          -> let v9 = coe MAlonzo.Code.Untyped.C_error_46 in
                                             coe
                                               (let v10 = coe C_E'45'force'45'ƛ_304 in
                                                coe
                                                  (coe
                                                     C_step_486
                                                     (coe
                                                        MAlonzo.Code.Untyped.C_case_40 (coe v9)
                                                        (coe v2))
                                                     (coe C_ξ'45'case_296 v10)))
                                        MAlonzo.Code.Untyped.C__'183'__22 v8 v9
                                          -> let v10
                                                   = seq
                                                       (coe v6)
                                                       (coe
                                                          MAlonzo.Code.Relation.Nullary.Negation.Core.du_contradiction_44
                                                          erased) in
                                             coe
                                               (case coe v10 of
                                                  C_step_486 v12 v13
                                                    -> coe
                                                         C_step_486
                                                         (coe
                                                            MAlonzo.Code.Untyped.C_case_40 (coe v12)
                                                            (coe v2))
                                                         (coe C_ξ'45'case_296 v13)
                                                  C_done_488 v12
                                                    -> case coe v12 of
                                                         C_unsat'8320'_206 v14 v15 v17
                                                           -> coe
                                                                C_step_486
                                                                (coe
                                                                   MAlonzo.Code.Untyped.C_error_46)
                                                                (coe
                                                                   C_E'45'case'45'unsat'8320'_328
                                                                   v14 v15)
                                                         C_unsat'8320''8331''8321'_212 v14 v16
                                                           -> coe
                                                                C_step_486
                                                                (coe
                                                                   MAlonzo.Code.Untyped.C_error_46)
                                                                (coe
                                                                   C_E'45'case'45'unsat'8321'_330
                                                                   v14)
                                                         _ -> MAlonzo.RTE.mazUnreachableError
                                                  _ -> MAlonzo.RTE.mazUnreachableError)
                                        MAlonzo.Code.Untyped.C_force_24 v8
                                          -> let v9
                                                   = seq
                                                       (coe v6)
                                                       (coe
                                                          MAlonzo.Code.Relation.Nullary.Negation.Core.du_contradiction_44
                                                          erased) in
                                             coe
                                               (case coe v9 of
                                                  C_step_486 v11 v12
                                                    -> coe
                                                         C_step_486
                                                         (coe
                                                            MAlonzo.Code.Untyped.C_case_40 (coe v11)
                                                            (coe v2))
                                                         (coe C_ξ'45'case_296 v12)
                                                  C_done_488 v11
                                                    -> case coe v11 of
                                                         C_unsat'8320'_206 v13 v14 v16
                                                           -> coe
                                                                C_step_486
                                                                (coe
                                                                   MAlonzo.Code.Untyped.C_error_46)
                                                                (coe
                                                                   C_E'45'case'45'unsat'8320'_328
                                                                   v13 v14)
                                                         C_unsat'8320''8331''8321'_212 v13 v15
                                                           -> coe
                                                                C_step_486
                                                                (coe
                                                                   MAlonzo.Code.Untyped.C_error_46)
                                                                (coe
                                                                   C_E'45'case'45'unsat'8321'_330
                                                                   v13)
                                                         _ -> MAlonzo.RTE.mazUnreachableError
                                                  _ -> MAlonzo.RTE.mazUnreachableError)
                                        MAlonzo.Code.Untyped.C_delay_26 v8
                                          -> let v9 = coe C_β'45'force_284 in
                                             coe
                                               (coe
                                                  C_step_486
                                                  (coe
                                                     MAlonzo.Code.Untyped.C_case_40 (coe v8)
                                                     (coe v2))
                                                  (coe C_ξ'45'case_296 v9))
                                        MAlonzo.Code.Untyped.C_con_28 v8
                                          -> let v9 = coe MAlonzo.Code.Untyped.C_error_46 in
                                             coe
                                               (let v10 = coe C_E'45'force'45'con_306 in
                                                coe
                                                  (coe
                                                     C_step_486
                                                     (coe
                                                        MAlonzo.Code.Untyped.C_case_40 (coe v9)
                                                        (coe v2))
                                                     (coe C_ξ'45'case_296 v10)))
                                        MAlonzo.Code.Untyped.C_constr_34 v8 v9
                                          -> let v10 = coe MAlonzo.Code.Untyped.C_error_46 in
                                             coe
                                               (let v11 = coe C_E'45'force'45'constr_308 in
                                                coe
                                                  (coe
                                                     C_step_486
                                                     (coe
                                                        MAlonzo.Code.Untyped.C_case_40 (coe v10)
                                                        (coe v2))
                                                     (coe C_ξ'45'case_296 v11)))
                                        MAlonzo.Code.Untyped.C_error_46
                                          -> let v8 = coe C_E'45'force_336 in
                                             coe
                                               (coe
                                                  C_step_486
                                                  (coe
                                                     MAlonzo.Code.Untyped.C_case_40 (coe v3)
                                                     (coe v2))
                                                  (coe C_ξ'45'case_296 v8))
                                        _ -> MAlonzo.RTE.mazUnreachableError
                                 C_want_8 v8 v9
                                   -> case coe v8 of
                                        0 -> let v10 = coe MAlonzo.Code.Untyped.C_error_46 in
                                             coe
                                               (let v11 = coe C_E'45'force'45'builtin_310 v9 in
                                                coe
                                                  (coe
                                                     C_step_486
                                                     (coe
                                                        MAlonzo.Code.Untyped.C_case_40 (coe v10)
                                                        (coe v2))
                                                     (coe C_ξ'45'case_296 v11)))
                                        1 -> case coe v9 of
                                               0 -> let v10
                                                          = coe
                                                              d_reduceBuiltin_250 (0 :: Integer)
                                                              v1 in
                                                    coe
                                                      (let v11 = coe C_β'45'force'45'builtin_286 in
                                                       coe
                                                         (coe
                                                            C_step_486
                                                            (coe
                                                               MAlonzo.Code.Untyped.C_case_40
                                                               (coe v10) (coe v2))
                                                            (coe C_ξ'45'case_296 v11)))
                                               _ -> let v10
                                                          = subInt (coe v9) (coe (1 :: Integer)) in
                                                    coe
                                                      (coe
                                                         C_step_486
                                                         (coe MAlonzo.Code.Untyped.C_error_46)
                                                         (coe C_E'45'case'45'unsat'8321'_330 v10))
                                        _ -> let v10 = subInt (coe v8) (coe (2 :: Integer)) in
                                             coe
                                               (coe
                                                  C_step_486 (coe MAlonzo.Code.Untyped.C_error_46)
                                                  (coe C_E'45'case'45'unsat'8320'_328 v10 v9))
                                 _ -> MAlonzo.RTE.mazUnreachableError)
                       C_fail_490
                         -> let v5 = coe MAlonzo.Code.Untyped.C_error_46 in
                            coe
                              (let v6 = coe C_E'45'force_336 in
                               coe
                                 (coe
                                    C_step_486
                                    (coe MAlonzo.Code.Untyped.C_case_40 (coe v5) (coe v2))
                                    (coe C_ξ'45'case_296 v6)))
                       _ -> MAlonzo.RTE.mazUnreachableError)
             MAlonzo.Code.Untyped.C_delay_26 v3
               -> coe
                    C_step_486 (coe MAlonzo.Code.Untyped.C_error_46)
                    (coe C_E'45'case'45'delay_322)
             MAlonzo.Code.Untyped.C_con_28 v3
               -> coe
                    C_step_486 (coe MAlonzo.Code.Untyped.C_error_46)
                    (coe C_E'45'case'45'con_324)
             MAlonzo.Code.Untyped.C_constr_34 v3 v4
               -> let v5
                        = coe
                            MAlonzo.Code.Untyped.CEK.du_lookup'63'_1220 (coe v3) (coe v2) in
                  coe
                    (case coe v5 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
                         -> coe
                              C_step_486 (coe du_iterApp_240 (coe v6) (coe v4))
                              (coe C_β'45'case_288 v6)
                       MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                         -> coe
                              C_step_486 (coe MAlonzo.Code.Untyped.C_error_46)
                              (coe C_E'45'case_302)
                       _ -> MAlonzo.RTE.mazUnreachableError)
             MAlonzo.Code.Untyped.C_case_40 v3 v4
               -> let v5 = d_progress_494 (coe v1) in
                  coe
                    (case coe v5 of
                       C_step_486 v7 v8
                         -> coe
                              C_step_486 (coe MAlonzo.Code.Untyped.C_case_40 (coe v7) (coe v2))
                              (coe C_ξ'45'case_296 v8)
                       _ -> MAlonzo.RTE.mazUnreachableError)
             MAlonzo.Code.Untyped.C_builtin_44 v3
               -> coe
                    C_step_486 (coe MAlonzo.Code.Untyped.C_error_46)
                    (coe C_E'45'case'45'builtin_326)
             MAlonzo.Code.Untyped.C_error_46
               -> coe C_step_486 v1 (coe C_E'45'case'45'error_342)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Untyped.C_builtin_44 v1
        -> coe C_done_488 (coe C_builtin_198)
      MAlonzo.Code.Untyped.C_error_46 -> coe C_fail_490
      _ -> MAlonzo.RTE.mazUnreachableError
-- Untyped.Reduction.determinism
d_determinism_1162
  = error
      "MAlonzo Runtime Error: postulate evaluated: Untyped.Reduction.determinism"
-- Untyped.Reduction._~ᵣ_
d__'126''7523'__1164 a0 a1 = ()
data T__'126''7523'__1164
  = C_reduce_1166 MAlonzo.Code.Untyped.T__'8866'_14
                  T__'10230''42'__344 T__'10230''42'__344
-- Untyped.Reduction.refl-~ᵣ
d_refl'45''126''7523'_1168 ::
  MAlonzo.Code.Untyped.T__'8866'_14 -> T__'126''7523'__1164
d_refl'45''126''7523'_1168 v0
  = coe C_reduce_1166 v0 (coe C_refl_346) (coe C_refl_346)
-- Untyped.Reduction.sym-~ᵣ
d_sym'45''126''7523'_1170 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'126''7523'__1164 -> T__'126''7523'__1164
d_sym'45''126''7523'_1170 ~v0 ~v1 v2
  = du_sym'45''126''7523'_1170 v2
du_sym'45''126''7523'_1170 ::
  T__'126''7523'__1164 -> T__'126''7523'__1164
du_sym'45''126''7523'_1170 v0
  = case coe v0 of
      C_reduce_1166 v2 v4 v5 -> coe C_reduce_1166 v2 v5 v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Untyped.Reduction.trans-~ᵣ
d_trans'45''126''7523'_1176 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'126''7523'__1164 ->
  T__'126''7523'__1164 -> T__'126''7523'__1164
d_trans'45''126''7523'_1176 ~v0 ~v1 ~v2 v3 v4
  = du_trans'45''126''7523'_1176 v3 v4
du_trans'45''126''7523'_1176 ::
  T__'126''7523'__1164 ->
  T__'126''7523'__1164 -> T__'126''7523'__1164
du_trans'45''126''7523'_1176 v0 v1
  = case coe v0 of
      C_reduce_1166 v3 v5 v6
        -> case coe v1 of
             C_reduce_1166 v8 v10 v11 -> coe C_reduce_1166 v3 v5 v11
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Untyped.Reduction.⟶-~ᵣ
d_'10230''45''126''7523'_1198 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'10230'__278 -> T__'126''7523'__1164
d_'10230''45''126''7523'_1198 ~v0 v1 v2
  = du_'10230''45''126''7523'_1198 v1 v2
du_'10230''45''126''7523'_1198 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'10230'__278 -> T__'126''7523'__1164
du_'10230''45''126''7523'_1198 v0 v1
  = coe
      C_reduce_1166 v0 (coe C__'10814'__348 v0 v1 (coe C_refl_346))
      (coe C_refl_346)
-- Untyped.Reduction.reduce-~ᵣ
d_reduce'45''126''7523'_1202 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'10230''42'__344 -> T__'126''7523'__1164
d_reduce'45''126''7523'_1202 v0 ~v1 v2
  = du_reduce'45''126''7523'_1202 v0 v2
du_reduce'45''126''7523'_1202 ::
  MAlonzo.Code.Untyped.T__'8866'_14 ->
  T__'10230''42'__344 -> T__'126''7523'__1164
du_reduce'45''126''7523'_1202 v0 v1
  = case coe v1 of
      C_refl_346 -> coe d_refl'45''126''7523'_1168 (coe v0)
      C__'10814'__348 v3 v5 v6
        -> coe
             du_trans'45''126''7523'_1176
             (coe du_'10230''45''126''7523'_1198 (coe v3) (coe v5))
             (coe du_reduce'45''126''7523'_1202 (coe v3) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Untyped.Reduction.integer
d_integer_1208 :: MAlonzo.Code.Builtin.Signature.T__'8866''9839'_4
d_integer_1208
  = coe
      MAlonzo.Code.RawU.du_tag2TyTag_234
      (coe MAlonzo.Code.RawU.C_integer_30)
-- Untyped.Reduction.con-integer
d_con'45'integer_1212 ::
  Integer -> Integer -> MAlonzo.Code.Untyped.T__'8866'_14
d_con'45'integer_1212 ~v0 v1 = du_con'45'integer_1212 v1
du_con'45'integer_1212 ::
  Integer -> MAlonzo.Code.Untyped.T__'8866'_14
du_con'45'integer_1212 v0
  = coe
      MAlonzo.Code.Untyped.C_con_28
      (coe MAlonzo.Code.RawU.C_tmCon_208 (coe d_integer_1208) (coe v0))
-- Untyped.Reduction.M₁
d_M'8321'_1226 :: MAlonzo.Code.Untyped.T__'8866'_14
d_M'8321'_1226
  = coe
      MAlonzo.Code.Untyped.C__'183'__22
      (coe
         MAlonzo.Code.Untyped.C__'183'__22
         (coe
            MAlonzo.Code.Untyped.C_ƛ_20
            (coe
               MAlonzo.Code.Untyped.C_ƛ_20
               (coe
                  MAlonzo.Code.Untyped.C__'183'__22
                  (coe
                     MAlonzo.Code.Untyped.C__'183'__22
                     (coe
                        MAlonzo.Code.Untyped.C_builtin_44
                        (coe MAlonzo.Code.Builtin.C_subtractInteger_6))
                     (coe
                        MAlonzo.Code.Untyped.C_'96'_18
                        (coe
                           MAlonzo.Code.Data.Fin.Base.C_suc_16
                           (coe MAlonzo.Code.Data.Fin.Base.C_zero_12))))
                  (coe
                     MAlonzo.Code.Untyped.C_'96'_18
                     (coe MAlonzo.Code.Data.Fin.Base.C_zero_12)))))
         (coe du_con'45'integer_1212 (coe (3 :: Integer))))
      (coe du_con'45'integer_1212 (coe (2 :: Integer)))
