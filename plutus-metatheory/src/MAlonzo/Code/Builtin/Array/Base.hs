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

module MAlonzo.Code.Builtin.Array.Base where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Data.Fin.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Builtin.Array.Base.Array
d_Array_6 :: () -> ()
d_Array_6 = erased
-- Builtin.Array.Base.lengthOfArray
agdaLengthOfArray ::
  forall xA.
    () -> MAlonzo.Code.Agda.Builtin.List.T_List_10 () xA -> Integer
agdaLengthOfArray = coe d_lengthOfArray_10
d_lengthOfArray_10 :: () -> [AgdaAny] -> Integer
d_lengthOfArray_10 ~v0 v1 = du_lengthOfArray_10 v1
du_lengthOfArray_10 :: [AgdaAny] -> Integer
du_lengthOfArray_10 v0
  = coe MAlonzo.Code.Data.List.Base.du_length_268 v0
-- Builtin.Array.Base.listToArray
agdaListToArray ::
  forall xA.
    () ->
    MAlonzo.Code.Agda.Builtin.List.T_List_10 () xA ->
    MAlonzo.Code.Agda.Builtin.List.T_List_10 () xA
agdaListToArray = coe d_listToArray_14
d_listToArray_14 :: () -> [AgdaAny] -> [AgdaAny]
d_listToArray_14 ~v0 v1 = du_listToArray_14 v1
du_listToArray_14 :: [AgdaAny] -> [AgdaAny]
du_listToArray_14 v0 = coe v0
-- Builtin.Array.Base.indexArray
agdaIndexArray ::
  forall xA.
    () ->
    MAlonzo.Code.Agda.Builtin.List.T_List_10 () xA ->
    Integer -> MAlonzo.Code.Agda.Builtin.Maybe.T_Maybe_10 () xA
agdaIndexArray = coe d_indexArray_18
d_indexArray_18 :: () -> [AgdaAny] -> Integer -> Maybe AgdaAny
d_indexArray_18 ~v0 v1 v2 = du_indexArray_18 v1 v2
du_indexArray_18 :: [AgdaAny] -> Integer -> Maybe AgdaAny
du_indexArray_18 v0 v1
  = case coe v1 of
      _ | coe geqInt (coe v1) (coe (0 :: Integer)) ->
          let v2
                = coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
                    (\ v2 ->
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
                          (coe MAlonzo.Code.Data.List.Base.du_length_268 v0))) in
          coe
            (case coe v2 of
               MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v3 v4
                 -> if coe v3
                      then coe
                             seq (coe v4)
                             (coe
                                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                (coe
                                   MAlonzo.Code.Data.List.Base.du_lookup_390 (coe v0)
                                   (coe MAlonzo.Code.Data.Fin.Base.du_fromℕ'60'_52 (coe v1))))
                      else coe
                             seq (coe v4) (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
               _ -> MAlonzo.RTE.mazUnreachableError)
      _ -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Builtin.Array.Base.maximumIndexCount
d_maximumIndexCount_42 :: Integer
d_maximumIndexCount_42 = coe (1024 :: Integer)
-- Builtin.Array.Base.indexAll
d_indexAll_44 :: () -> [AgdaAny] -> [Integer] -> Maybe [AgdaAny]
d_indexAll_44 ~v0 v1 v2 = du_indexAll_44 v1 v2
du_indexAll_44 :: [AgdaAny] -> [Integer] -> Maybe [AgdaAny]
du_indexAll_44 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      (:) v2 v3
        -> let v4 = d_indexArray_18 erased (coe v0) (coe v2) in
           coe
             (case coe v4 of
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
                  -> let v6 = coe du_indexAll_44 (coe v0) (coe v3) in
                     coe
                       (case coe v6 of
                          MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
                            -> coe
                                 MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v5) (coe v7))
                          MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v6
                          _ -> MAlonzo.RTE.mazUnreachableError)
                MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v4
                _ -> MAlonzo.RTE.mazUnreachableError)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Builtin.Array.Base.multiIndexArray
agdaMultiIndexArray ::
  forall xA.
    () ->
    MAlonzo.Code.Agda.Builtin.List.T_List_10 () xA ->
    MAlonzo.Code.Agda.Builtin.List.T_List_10 () Integer ->
    MAlonzo.Code.Agda.Builtin.Maybe.T_Maybe_10
      () (MAlonzo.Code.Agda.Builtin.List.T_List_10 () xA)
agdaMultiIndexArray = coe d_multiIndexArray_92
d_multiIndexArray_92 ::
  () -> [AgdaAny] -> [Integer] -> Maybe [AgdaAny]
d_multiIndexArray_92 ~v0 v1 v2 = du_multiIndexArray_92 v1 v2
du_multiIndexArray_92 :: [AgdaAny] -> [Integer] -> Maybe [AgdaAny]
du_multiIndexArray_92 v0 v1
  = let v2
          = coe
              MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
              (\ v2 ->
                 coe
                   MAlonzo.Code.Data.Nat.Properties.du_'8804''7495''8658''8804'_2854
                   (coe MAlonzo.Code.Data.List.Base.du_length_268 v1))
              (coe
                 MAlonzo.Code.Data.Nat.Properties.du_'8804''8658''8804''7495'_2866)
              (coe
                 MAlonzo.Code.Relation.Nullary.Decidable.Core.d_T'63'_72
                 (coe
                    MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                    (coe MAlonzo.Code.Data.List.Base.du_length_268 v1)
                    (coe d_maximumIndexCount_42))) in
    coe
      (case coe v2 of
         MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v3 v4
           -> if coe v3
                then coe seq (coe v4) (coe du_indexAll_44 (coe v0) (coe v1))
                else coe
                       seq (coe v4) (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
         _ -> MAlonzo.RTE.mazUnreachableError)
