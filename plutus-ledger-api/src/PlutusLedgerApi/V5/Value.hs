{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DerivingVia #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE TemplateHaskell #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# OPTIONS_GHC -fno-omit-interface-pragmas #-}

module PlutusLedgerApi.V5.Value (Value (..), MintValue (..)) where

import GHC.Generics (Generic)
import PlutusTx qualified
import PlutusTx.Blueprint.Class (HasBlueprintSchema (..))
import PlutusTx.Blueprint.Definition (HasBlueprintDefinition (..), definitionIdFromType)
import PlutusTx.Builtins.Internal qualified as BI
import PlutusTx.Builtins.V5 qualified as B
import PlutusTx.Eq qualified as Tx
import Prettyprinter (Pretty (..))
import Prelude

newtype Value = Value {unValue :: B.BuiltinValue}
  deriving stock (Generic)

instance Show Value where
  showsPrec n (Value (BI.BuiltinValue v)) = showsPrec n v

instance Pretty Value where
  pretty (Value (BI.BuiltinValue v)) = pretty v

instance Eq Value where
  Value (BI.BuiltinValue x) == Value (BI.BuiltinValue y) = x == y

instance Tx.Eq Value where
  {-# INLINEABLE (==) #-}
  Value x == Value y = B.equalsData (B.mkValue x) (B.mkValue y)

instance PlutusTx.ToData Value where
  {-# INLINEABLE toBuiltinData #-}
  toBuiltinData (Value v) = B.mkValue v

instance PlutusTx.FromData Value where
  {-# INLINEABLE fromBuiltinData #-}
  fromBuiltinData d = B.chooseData d absent absent absent absent absent native ()
    where
      absent _ = Nothing
      native _ = Just (Value (B.unsafeDataAsValue d))

instance PlutusTx.UnsafeFromData Value where
  {-# INLINEABLE unsafeFromBuiltinData #-}
  unsafeFromBuiltinData d = Value (B.unsafeDataAsValue d)

instance HasBlueprintDefinition Value where
  type Unroll Value = '[Value]
  definitionId = definitionIdFromType @Value

instance HasBlueprintSchema Value refs where
  schema = schema @B.BuiltinData @refs

PlutusTx.makeLift ''Value

newtype MintValue = MintValue {unMintValue :: B.BuiltinValue}
  deriving stock (Generic)
  deriving
    (Show, Pretty, Eq, Tx.Eq, PlutusTx.ToData, PlutusTx.FromData, PlutusTx.UnsafeFromData)
    via Value

instance HasBlueprintDefinition MintValue where
  type Unroll MintValue = '[MintValue]
  definitionId = definitionIdFromType @MintValue

instance HasBlueprintSchema MintValue refs where
  schema = schema @B.BuiltinData @refs

PlutusTx.makeLift ''MintValue
