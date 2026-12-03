{-# LANGUAGE TemplateHaskell #-}

module PlutusCore.Evaluation.Machine.BuiltinCostModel.FieldTH (makeCostFields) where

import Data.List (stripPrefix)
import Language.Haskell.TH

-- For each field, e.g. paramAddInteger, generate a typed costAddInteger holding
-- its record projection and the five Haskell shapes. The field names and arities
-- are shared with the public cost model used for serialization.
makeCostFields :: Name -> Name -> Name -> Q [Dec]
makeCostFields record key constructor = do
  TyConI (DataD _ _ _ _ [RecC recordConstructor fields] _) <- reify record
  entries <- traverse makeField fields
  let allKeys = mkName "costFields"
  pure $
    concat [decs | (_, _, decs) <- entries]
      ++ [ SigD allKeys (AppT (ConT record) (ConT key))
         , ValD
             (VarP allKeys)
             (NormalB (RecConE recordConstructor [(field, VarE name) | (field, name, _) <- entries]))
             []
         ]
  where
    makeField (field, _, AppT (VarT _) arity)
      | Just suffix <- stripPrefix "param" (nameBase field) = do
          let name = mkName ("cost" ++ suffix)
          shapes <- traverse (resolveShape suffix) "ABCDE"
          let body = foldl AppE (ConE constructor) (map VarE (field : shapes))
          pure
            ( field
            , name
            ,
              [ SigD name (AppT (ConT key) arity)
              , ValD (VarP name) (NormalB body) []
              , PragmaD (InlineP name Inline FunLike AllPhases)
              ]
            )
    makeField (field, _, ty) = fail $ "Unexpected cost model field " ++ show field ++ " :: " ++ pprint ty
    resolveShape suffix variant = do
      let name = variant : ".shape" ++ suffix
      lookupValueName name >>= maybe (fail $ "Missing builtin cost shape " ++ name) pure
