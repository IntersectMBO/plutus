{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE TypeApplications #-}
-- 'hasInstances' only exists for its constraints
{-# OPTIONS_GHC -Wno-redundant-constraints #-}

-- | Tests for the Haskell instances of the Data-backed ledger API types.
module Spec.Data.Instances (tests, txInfo) where

import Control.DeepSeq (NFData, rnf)
import Control.Exception (ErrorCall (..), evaluate, try)
import PlutusCore.Data qualified as PLC
import PlutusLedgerApi.V1.Data.Contexts qualified as V1
import PlutusLedgerApi.V1.Data.Interval qualified as Interval
import PlutusLedgerApi.V1.Data.Value qualified as V1
import PlutusLedgerApi.V1.Scripts (Datum (..), DatumHash)
import PlutusLedgerApi.V2.Data.Contexts qualified as V2
import PlutusLedgerApi.V3.Data.Contexts qualified as V3
import PlutusLedgerApi.V3.Data.MintValue qualified as V3
import PlutusLedgerApi.V3.Data.Tx qualified as V3
import PlutusLedgerApi.V4.Data.Address qualified as V4
import PlutusLedgerApi.V4.Data.Contexts qualified as V4
import PlutusLedgerApi.V4.Data.Tx qualified as V4
import PlutusTx.Builtins.Internal (BuiltinData (..))
import PlutusTx.Data.AssocMap qualified as Map
import PlutusTx.Data.List qualified as List
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertBool, assertFailure, testCase, (@?=))

tests :: TestTree
tests =
  testGroup
    "Haskell instances"
    [ testCase "all types have Eq, Show and NFData" $ allInstances @?= ()
    , testGroup
        "Eq is syntactic"
        [ testCase "Map: same entries" $ mapAB @?= Map.unsafeFromSOPList [(1, 10), (2, 20)]
        , testCase "Map: reordered entries" $
            assertBool "should differ" $
              mapAB /= Map.unsafeFromSOPList [(2, 20), (1, 10)]
        , testCase "Map: duplicate key" $
            assertBool "should differ" $
              mapAB /= Map.unsafeFromSOPList [(1, 10), (2, 20), (1, 10)]
        , testCase "TxInfo: same fields" $ txInfo [datumA, datumB] @?= txInfo [datumA, datumB]
        , testCase "TxInfo: reordered map" $
            assertBool "should differ" $
              txInfo [datumA, datumB] /= txInfo [datumB, datumA]
        ]
    , testGroup
        "NFData forces the underlying Data"
        [ testCase "Map" $ forcesBottom (Map.singleton (1 :: Integer) bottom)
        , testCase "List" $ forcesBottom (List.singleton bottom)
        , testCase "TxInfo" $ forcesBottom (txInfo [("aa", Datum bottom)])
        , testCase "TxInfo without bottoms" $ evaluate (rnf (txInfo [datumA, datumB]))
        ]
    ]

mapAB :: Map.Map Integer Integer
mapAB = Map.unsafeFromSOPList [(1, 10), (2, 20)]

datumA, datumB :: (DatumHash, Datum)
datumA = ("aa", Datum (BuiltinData (PLC.I 1)))
datumB = ("bb", Datum (BuiltinData (PLC.I 2)))

txInfo :: [(DatumHash, Datum)] -> V3.TxInfo
txInfo datums =
  V3.TxInfo
    { V3.txInfoInputs = List.nil
    , V3.txInfoReferenceInputs = List.nil
    , V3.txInfoOutputs = List.nil
    , V3.txInfoFee = 0
    , V3.txInfoMint = V3.emptyMintValue
    , V3.txInfoTxCerts = List.nil
    , V3.txInfoWdrl = Map.empty
    , V3.txInfoValidRange = Interval.always
    , V3.txInfoSignatories = List.nil
    , V3.txInfoRedeemers = Map.empty
    , V3.txInfoData = Map.unsafeFromSOPList datums
    , V3.txInfoId = V3.TxId "cc"
    , V3.txInfoVotes = Map.empty
    , V3.txInfoProposalProcedures = List.nil
    , V3.txInfoCurrentTreasuryAmount = Nothing
    , V3.txInfoTreasuryDonation = Nothing
    }

-- | A lazy bottom buried inside a 'BuiltinData'.
bottom :: BuiltinData
bottom = BuiltinData (PLC.List [PLC.I (error bottomMessage)])

bottomMessage :: String
bottomMessage = "forced"

forcesBottom :: NFData a => a -> Assertion
forcesBottom a =
  try (evaluate (rnf a)) >>= \case
    Left (ErrorCall msg) -> msg @?= bottomMessage
    Right () -> assertFailure "rnf did not force the underlying Data"

-- | Only typechecks if the type has all the instances.
hasInstances :: forall a. (Eq a, Show a, NFData a) => ()
hasInstances = ()

allInstances :: ()
allInstances =
  mconcat
    [ hasInstances @(Map.Map Integer Integer)
    , hasInstances @(List.List Integer)
    , hasInstances @V1.Value
    , hasInstances @V1.Lovelace
    , hasInstances @V1.TxOut
    , hasInstances @V1.TxInInfo
    , hasInstances @V1.ScriptPurpose
    , hasInstances @V1.TxInfo
    , hasInstances @V1.ScriptContext
    , hasInstances @V2.TxOut
    , hasInstances @V2.TxInInfo
    , hasInstances @V2.TxInfo
    , hasInstances @V2.ScriptContext
    , hasInstances @V3.MintValue
    , hasInstances @V3.ColdCommitteeCredential
    , hasInstances @V3.HotCommitteeCredential
    , hasInstances @V3.DRepCredential
    , hasInstances @V3.DRep
    , hasInstances @V3.Delegatee
    , hasInstances @V3.TxCert
    , hasInstances @V3.Voter
    , hasInstances @V3.Vote
    , hasInstances @V3.GovernanceActionId
    , hasInstances @V3.Committee
    , hasInstances @V3.Constitution
    , hasInstances @V3.ProtocolVersion
    , hasInstances @V3.ChangedParameters
    , hasInstances @V3.GovernanceAction
    , hasInstances @V3.ProposalProcedure
    , hasInstances @V3.ScriptPurpose
    , hasInstances @V3.ScriptInfo
    , hasInstances @V3.TxInInfo
    , hasInstances @V3.TxInfo
    , hasInstances @V3.ScriptContext
    , hasInstances @V4.AccountId
    , hasInstances @V4.Address
    , hasInstances @V4.TxOut
    , hasInstances @V4.GovernanceActionId
    , hasInstances @V4.Committee
    , hasInstances @V4.Constitution
    , hasInstances @V4.ProtocolVersion
    , hasInstances @V4.GovernanceAction
    , hasInstances @V4.ProposalProcedure
    , hasInstances @V4.AccountBalanceInterval
    , hasInstances @V4.AccountBalanceIntervals
    , hasInstances @V4.TxCert
    , hasInstances @V4.ScriptPurpose
    , hasInstances @V4.TxInInfo
    , hasInstances @V4.TxInfo
    , hasInstances @V4.TopTxInfoSimplified
    , hasInstances @V4.TopTxInfo
    , hasInstances @V4.ScriptInfo
    , hasInstances @V4.ScriptContext
    ]
