-- editorconfig-checker-disable-file
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE Strict #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE ViewPatterns #-}
{-# LANGUAGE NoImplicitPrelude #-}

module Cardano.Constitution.Validator.Data.Common
  ( withChangedParams
  , ChangedParams
  , ConstitutionValidator
  , validateParamValue
  ) where

import Cardano.Constitution.Config
import Data.Coerce
import PlutusLedgerApi.Data.V3
import PlutusTx.Builtins qualified as B
import PlutusTx.Builtins.Internal qualified as BI
import PlutusTx.List as List
import PlutusTx.NonCanonicalRational as NCRatio
import PlutusTx.Prelude as Tx

type ConstitutionValidator =
  ScriptContext
  -- ^ Deep inside is the changed-parameters proposal
  -> BuiltinUnit
  -- ^ No-error means the proposal conforms to the constitution

type ChangedParams = BI.BuiltinList (BI.BuiltinPair BuiltinData BuiltinData)

{- HLINT ignore "Redundant lambda" -}
-- I like to see until where it supposed to be first applied.
{- HLINT ignore "Collapse lambdas" -}
-- I like to see and comment on each arg
withChangedParams :: (ChangedParams -> Bool) -> ConstitutionValidator
withChangedParams fun (scriptContextToValidGovAction -> validGovAction) =
  case validGovAction of
    Just cparams ->
      if fun cparams
        then BI.unitval
        else traceError "ChangedParams failed to validate"
    Nothing -> BI.unitval -- this is a treasury withdrawal, we just accept it
{-# INLINEABLE withChangedParams #-}

validateParamValue :: ParamValue -> BuiltinData -> Bool
validateParamValue = \case
  ParamInteger preds -> validatePreds preds . B.unsafeDataAsI
  ParamIntegerWithZeroOrRanges preds ranges -> \actualValueData ->
    let value = B.unsafeDataAsI actualValueData
     in validatePreds preds value && List.all (validateZeroOrRange value) ranges
  ParamRational preds -> validatePreds preds . coerce . unsafeFromBuiltinData @NonCanonicalRational
  ParamList paramValues -> validateParamValues paramValues . BI.unsafeDataAsList
  -- accept the actual proposed value without examining it
  ParamAny -> const True
  -- See Note [Optional parameter values]
  ParamMaybe paramValue -> validateMaybeParamValue paramValue . BI.unsafeDataAsConstr
  where
    validateMaybeParamValue
      :: ParamValue -> BI.BuiltinPair Integer (BI.BuiltinList BuiltinData) -> Bool
    validateMaybeParamValue paramValue constr =
      BI.caseInteger
        (BI.fst constr)
        [ -- `Just v`: validate v
          BI.unsafeCaseList
            ( \x xs ->
                validateParamValue paramValue x
                  && B.fromOpaque (BI.null xs)
            )
        , \constrArgs ->
            -- `Nothing`: unsets the parameter
            B.fromOpaque (BI.null constrArgs)
        ]
        (BI.snd constr)

    validateParamValues :: [ParamValue] -> BI.BuiltinList BuiltinData -> Bool
    validateParamValues = \case
      (paramValueHd : paramValueTl) -> \actualValueData ->
        -- if actualValueData is not a cons, it will error
        validateParamValue paramValueHd (BI.head actualValueData)
          && validateParamValues paramValueTl (BI.tail actualValueData)
      -- if reached the end of list of param-values to check, ensure no more proposed data are left
      [] -> B.fromOpaque . BI.null

    validatePreds :: forall a. Tx.Ord a => Predicates a -> a -> Bool
    validatePreds (Predicates preds) (validatePred -> validatePredAppliedToActual) =
      List.all validatePredAppliedToActual preds

    validatePred :: forall a. Tx.Ord a => a -> Predicate a -> Bool
    validatePred actualValue (predKey, expectedPredValues) =
      List.all meaningWithActual expectedPredValues
      where
        -- we find the meaning (function) from the PredKey
        meaning = defaultPredMeanings predKey
        -- apply the meaning to actual value: expectedValue is 1st argument, actualValue is 2nd argument
        meaningWithActual = (`meaning` actualValue)
{-# INLINEABLE validateParamValue #-}

scriptContextToValidGovAction :: ScriptContext -> Maybe ChangedParams
scriptContextToValidGovAction =
  governanceActionToValidGovAction
    . ppGovernanceAction
    . scriptInfoToProposalProcedure
    . scriptContextScriptInfo
  where
    scriptInfoToProposalProcedure :: ScriptInfo -> ProposalProcedure
    scriptInfoToProposalProcedure si =
      case si of
        (ProposingScript _ pp) -> pp
        _ ->
          traceError
            "Not a ProposalProcedure. This should not ever happen, because ledger should guard before, against it."

    governanceActionToValidGovAction :: GovernanceAction -> Maybe ChangedParams
    governanceActionToValidGovAction govAction =
      BI.casePair (BI.unsafeDataAsConstr (toBuiltinData govAction)) $ \i args ->
        BI.caseInteger
          i
          [ -- 0: ParameterChange
            Just (BI.unsafeDataAsMap (BI.head (BI.tail args)))
          , -- 1: HardForkInitiation
            traceError
              "Not a ChangedParams. This should not ever happen, because ledger should guard before, against it."
          , -- 2: TreasuryWithdrawals
            Nothing
          ]
{-# INLINEABLE scriptContextToValidGovAction #-}
