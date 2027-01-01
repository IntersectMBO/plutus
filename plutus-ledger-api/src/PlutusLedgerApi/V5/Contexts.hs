-- editorconfig-checker-disable-file
{-# LANGUAGE BlockArguments #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DeriveAnyClass #-}
{-# LANGUAGE DerivingVia #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE NamedFieldPuns #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RecordWildCards #-}
{-# LANGUAGE TemplateHaskell #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE ViewPatterns #-}
{-# LANGUAGE NoImplicitPrelude #-}
{-# OPTIONS_GHC -Wno-simplifiable-class-constraints #-}
-- needed for asData pattern synonyms
{-# OPTIONS_GHC -fexpose-all-unfoldings #-}
{-# OPTIONS_GHC -fno-omit-interface-pragmas #-}
{-# OPTIONS_GHC -fno-specialise #-}
{-# OPTIONS_GHC -fno-strictness #-}

module PlutusLedgerApi.V5.Contexts
  ( TxInInfo (..)
  , TxInfo (..)
  , TopTxInfoSimplified (..)
  , TopTxInfo (..)
  , ScriptInfo (..)
  , ScriptContext (..)
  ) where

import GHC.Generics (Generic)
import PlutusLedgerApi.V2 qualified as V2
import PlutusLedgerApi.V3.Tx qualified as V3
import PlutusLedgerApi.V4.Contexts
  ( AccountBalanceIntervals
  , AccountId
  , GovernanceActionId
  , ProposalProcedure
  , ScriptPurpose
  , TxCert
  , Vote
  , Voter
  )
import PlutusLedgerApi.V4.Time (POSIXTimeRange)
import PlutusLedgerApi.V4.Tx (TxOutRef)
import PlutusLedgerApi.V5.Tx (TxOut)
import PlutusLedgerApi.V5.Value (MintValue)
import PlutusTx (makeIsDataSchemaAsList, makeIsDataSchemaIndexed)
import PlutusTx.AssocMap (Map)
import PlutusTx.Blueprint.Definition (HasBlueprintDefinition, definitionRef)
import PlutusTx.Eq qualified as PlutusTx
import PlutusTx.Lift (makeLift)
import Prettyprinter (nest, vsep, (<+>))
import Prettyprinter.Extras (Pretty (pretty), PrettyShow (PrettyShow))
import Prelude qualified as Haskell

-- | An input of a pending transaction.
data TxInInfo = TxInInfo
  { txInInfoOutRef :: TxOutRef
  , txInInfoResolved :: TxOut
  }
  deriving stock (Generic, Haskell.Show, Haskell.Eq)
  deriving anyclass (HasBlueprintDefinition)

PlutusTx.deriveEq ''TxInInfo

instance Pretty TxInInfo where
  pretty TxInInfo {txInInfoOutRef, txInInfoResolved} =
    pretty txInInfoOutRef <+> "->" <+> pretty txInInfoResolved

data TxInfo = TxInfo
  { txInfoId :: V3.TxId
  , txInfoSubTxIx :: Haskell.Maybe Haskell.Integer
  , txInfoInputs :: [TxInInfo]
  , txInfoReferenceInputs :: [TxInInfo]
  , txInfoOutputs :: [TxOut]
  , txInfoMint :: MintValue
  , txInfoTxCerts :: [TxCert]
  , txInfoWithdrawals :: Map V2.Credential V2.Lovelace
  , txInfoDirectDeposits :: Map V2.Credential V2.Lovelace
  , txInfoAccountBalanceIntervals :: AccountBalanceIntervals
  , txInfoValidRange :: POSIXTimeRange
  , txInfoGuards :: [V2.Credential]
  , txInfoRequiredTopLevelGuards :: Map V2.Credential (Haskell.Maybe V2.Datum)
  , txInfoRedeemers :: Map ScriptPurpose V2.Redeemer
  , txInfoData :: Map V2.DatumHash V2.Datum
  , txInfoVotes :: Map Voter (Map GovernanceActionId Vote)
  , txInfoProposalProcedures :: [ProposalProcedure]
  , txInfoCurrentTreasuryAmount :: Haskell.Maybe V2.Lovelace
  , txInfoTreasuryDonation :: V2.Lovelace
  }
  deriving stock (Generic, Haskell.Show, Haskell.Eq)
  deriving anyclass (HasBlueprintDefinition)

instance Pretty TxInfo where
  pretty TxInfo {..} =
    vsep
      [ "TxId:" <+> pretty txInfoId
      , "Sub-transaction index:" <+> pretty txInfoSubTxIx
      , "Inputs:" <+> pretty txInfoInputs
      , "Reference inputs:" <+> pretty txInfoReferenceInputs
      , "Outputs:" <+> pretty txInfoOutputs
      , "Value minted:" <+> pretty txInfoMint
      , "TxCerts:" <+> pretty txInfoTxCerts
      , "Withdrawals:" <+> pretty txInfoWithdrawals
      , "Direct deposits:" <+> pretty txInfoDirectDeposits
      , "Account balance intervals:" <+> pretty txInfoAccountBalanceIntervals
      , "Valid range:" <+> pretty txInfoValidRange
      , "Guards:" <+> pretty txInfoGuards
      , "Required top-level guards:" <+> pretty txInfoRequiredTopLevelGuards
      , "Redeemers:" <+> pretty txInfoRedeemers
      , "Datums:" <+> pretty txInfoData
      , "Votes:" <+> pretty txInfoVotes
      , "Proposal procedures:" <+> pretty txInfoProposalProcedures
      , "Current treasury amount:" <+> pretty txInfoCurrentTreasuryAmount
      , "Treasury donation:" <+> pretty txInfoTreasuryDonation
      ]

data TopTxInfoSimplified = TopTxInfoSimplified
  { ttisIds :: [V3.TxId]
  {-^ List of all `TxId`s fro the whole transaction, including the top-level transaction, which is
  always going to be the last one in the list. -}
  , ttisInputs :: [TxInInfo]
  -- ^ Concatenated list of all `txInfoInputs`'
  , ttisReferenceInputs :: [TxInInfo]
  -- ^ Concatenated list of all `txInfoReferenceInputs`'
  , ttisOutputs :: [TxOut]
  -- ^ Concatenated list of all `txInfoOutputs`'
  , ttisMints :: MintValue
  -- ^ `MintValue`s from all `txInfoMint` with positive amounts
  , ttisBurns :: MintValue
  -- ^ `MintValue`s from all `txInfoMint` with negative amounts
  , ttisTxCerts :: [TxCert]
  {-^ Concatenated list of all `ttisTxCerts`'. Note, that unlike individual lists in each
  `txInfoTxCerts`, this one can contain duplicates. -}
  , ttisWithdrawals :: Map V2.Credential V2.Lovelace
  -- ^ Union of all `txInfoWithdrawals` with a sum on the range for duplicate credentials
  , ttisDirectDeposits :: Map V2.Credential V2.Lovelace
  -- ^ Union of all `txInfoWithdrawals` with a sum on the range for duplicate credentials
  , ttisValidRange :: POSIXTimeRange
  -- ^ Intersection of all validity intervals from within the whole transaction
  , ttisGuards :: [V2.Credential]
  -- ^ Concatenated list of all `txInfoGuards`'
  , ttisRequiredTopLevelGuards :: [V2.Credential]
  {-^ Deduplicated set of required top level guards. It is impossible to keep the range of the Map
  due to potential presence of duplicates in the domain between different sub-transactions,
  therefore the range is eliminated. -}
  , ttisRedeemerHashes :: [V2.ScriptHash]
  {-^ Union of all of the `ScriptHash`es from all of the `Redeemer`s. Note that it is
  not possible to preserve actual `Redeemer`s or `ScriptPurpose`s
  upon `union` operation due to potential duplicates in the domain. Therefore it is collapsed to
  a list of `ScriptHash`s with duplicates removed. -}
  , ttisData :: Map V2.DatumHash V2.Datum
  {-^ Union of all `txInfoData`. Duplicates are simply removed, since domain and range are
  a one-to-one mapping. -}
  , ttisVotes :: Map Voter (Map GovernanceActionId Vote)
  {-^ Union of all of the votes. Note that a vote in a sub-sequent sub-transaction or a top level
  transaction can replace a vote from a prior sub-transaction. -}
  , ttisProposalProcedures :: [ProposalProcedure]
  -- ^ Concatenated list of all `ProposalPrecedure`s.
  , ttisCurrentTreasuryAmount :: Haskell.Maybe V2.Lovelace
  {-^ Value of the treasury, which will be present if any of sub-transactions or top level
  transaction included such value -}
  , ttisTreasuryDonations :: V2.Lovelace
  -- ^ Sum of all `txInfoTreasuryDonation`s
  }
  deriving stock (Generic, Haskell.Show, Haskell.Eq)
  deriving anyclass (HasBlueprintDefinition)
  deriving (Pretty) via (PrettyShow TopTxInfoSimplified)

data TopTxInfo = TopTxInfo
  { topTxInfoSubTransactions :: [TxInfo]
  {-^ List of `TxInfo`s for all sub-transactions. Not that `TxInfo` for the top level transaction
  itslef is not present in this list. -}
  , topTxInfoDatums :: Map V3.TxId V2.Datum
  {-^ Datums supplied in `requiredTopLevelGuards` for that script. Plutus scripts require a datum
  to be supplied when listed `requiredTopLevelGuards`. That `Map` will be empty if none of the
  transactions within the whole transaction require Plutus scripts to be present in `Guards` -}
  , topTxInfoStartingAccountBalanceIntervals :: AccountBalanceIntervals
  {-^ This is a field that allows top level transaction to specify the balance intervals before
  the whole transaction is applied -}
  , topTxInfoSimplified :: TopTxInfoSimplified
  {-^ Aggregated view on the whole transaction, namely information about sub-transactions and the
  top level transaction all concatenated together with loss of some information -}
  }
  deriving stock (Generic, Haskell.Show, Haskell.Eq)
  deriving anyclass (HasBlueprintDefinition)
  deriving (Pretty) via (PrettyShow TopTxInfo)

data ScriptInfo
  = MintingScript V2.CurrencySymbol
  | SpendingScript TxOutRef (Haskell.Maybe V2.Datum)
  | WithdrawingScript AccountId
  | CertifyingScript
      Haskell.Integer
      -- ^ 0-based index of the given `TxCert` in `txInfoTxCerts`
      TxCert
  | VotingScript Voter
  | ProposingScript
      Haskell.Integer
      -- ^ 0-based index of the given `ProposalProcedure` in `txInfoProposalProcedures`
      ProposalProcedure
  | {-| Whenever a `Guard` is executed at the top transaction level it will include extra
    information about potential sub-transactions. In other words for sub-transactions this is
    guaranteed to be `Nothing`, while for top level transactions this is guaranteed to be
    `Just` -}
    GuardingScript
      Haskell.Integer
      (Haskell.Maybe TopTxInfo)
  deriving stock (Generic, Haskell.Show, Haskell.Eq)
  deriving anyclass (HasBlueprintDefinition)
  deriving (Pretty) via (PrettyShow ScriptInfo)

data ScriptContext = ScriptContext
  { scriptContextTxInfo :: TxInfo
  -- ^ Information about the transaction the currently-executing script is included in
  , scriptContextRedeemer :: V2.Redeemer
  -- ^ Redeemer for the currently-executing script
  , scriptContextScriptInfo :: ScriptInfo
  {-^ the purpose of the currently-executing script, along with information associated
  with the purpose -}
  , scriptContextScriptHash :: V2.ScriptHash
  -- ^ Hash of the script that is being executed
  }
  deriving stock (Generic, Haskell.Eq, Haskell.Show)
  deriving anyclass (HasBlueprintDefinition)

instance Pretty ScriptContext where
  pretty ScriptContext {..} =
    vsep
      [ "ScriptInfo:" <+> pretty scriptContextScriptInfo
      , "ScriptHash:" <+> pretty scriptContextScriptHash
      , nest 2 (vsep ["TxInfo:", pretty scriptContextTxInfo])
      , nest 2 (vsep ["Redeemer:", pretty scriptContextRedeemer])
      ]

$(makeLift ''TxInInfo)
$(makeIsDataSchemaAsList ''TxInInfo)

$(makeLift ''TxInfo)
$(makeIsDataSchemaAsList ''TxInfo)

$(makeLift ''TopTxInfoSimplified)
$(makeIsDataSchemaAsList ''TopTxInfoSimplified)

$(makeLift ''TopTxInfo)
$(makeIsDataSchemaAsList ''TopTxInfo)

$(makeLift ''ScriptInfo)
$( makeIsDataSchemaIndexed
     ''ScriptInfo
     [ ('MintingScript, 0)
     , ('SpendingScript, 1)
     , ('WithdrawingScript, 2)
     , ('CertifyingScript, 3)
     , ('VotingScript, 4)
     , ('ProposingScript, 5)
     , ('GuardingScript, 6)
     ]
 )

$(makeLift ''ScriptContext)
$(makeIsDataSchemaAsList ''ScriptContext)
