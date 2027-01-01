module PlutusLedgerApi.V5
  ( module Contexts
  , module Tx
  , module Value
  , serialiseCompiledCode
  , deserialiseScript
  , evaluateScriptRestricting
  , evaluateScriptCounting
  , EvaluationContext.mkEvaluationContext
  , EvaluationContext.EvaluationContext
  ) where

import PlutusLedgerApi.Common qualified as Common
import PlutusLedgerApi.V5.Contexts as Contexts
import PlutusLedgerApi.V5.EvaluationContext qualified as EvaluationContext
import PlutusLedgerApi.V5.Tx as Tx
import PlutusLedgerApi.V5.Value as Value
import PlutusTx.Code (CompiledCode)

serialiseCompiledCode :: CompiledCode a -> Common.SerialisedScript
serialiseCompiledCode = Common.serialiseCompiledCodeForVersion thisLedgerLanguage

{-| An alias to the Plutus ledger language this module exposes at runtime.
 MAYBE: Use CPP '__FILE__' + some TH to automate this. -}
thisLedgerLanguage :: Common.PlutusLedgerLanguage
thisLedgerLanguage = Common.PlutusV5

{-| The deserialization from a serialised script into a `ScriptForEvaluation`,
ready to be evaluated on-chain.
Called inside phase-1 validation (i.e., deserialisation error is a phase-1 error). -}
deserialiseScript
  :: forall m
   . Common.MonadError Common.ScriptDecodeError m
  => Common.MajorProtocolVersion
  -- ^ which major protocol version the script was submitted in.
  -> Common.SerialisedScript
  -- ^ the script to deserialise.
  -> m Common.ScriptForEvaluation
deserialiseScript = Common.deserialiseScript thisLedgerLanguage

{-| Evaluates a script, returning the minimum budget that the script would need
to evaluate successfully. This will take as long as the script takes, if you need to
limit the execution time of the script also, you can use 'evaluateScriptRestricting', which
also returns the used budget. -}
evaluateScriptCounting
  :: Common.MajorProtocolVersion
  -- ^ Which protocol version to run the operation in
  -> Common.VerboseMode
  -- ^ Whether to produce log output
  -> EvaluationContext.EvaluationContext
  -- ^ Includes the cost model to use for tallying up the execution costs
  -> Common.ScriptForEvaluation
  -- ^ The script to evaluate
  -> Common.Data
  -- ^ The @ScriptContext@ argument to the script
  -> (Common.LogOutput, Either Common.EvaluationError Common.ExBudget)
evaluateScriptCounting mpv verbose ec s arg =
  Common.evaluateScriptCounting thisLedgerLanguage mpv verbose ec s [arg]

{-| Evaluates a script, with a cost model and a budget that restricts how many
resources it can use according to the cost model. Also returns the budget that
was actually used.

Can be used to calculate budgets for scripts, but even in this case you must give
a limit to guard against scripts that run for a long time or loop. -}
evaluateScriptRestricting
  :: Common.MajorProtocolVersion
  -- ^ Which protocol version to run the operation in
  -> Common.VerboseMode
  -- ^ Whether to produce log output
  -> EvaluationContext.EvaluationContext
  -- ^ Includes the cost model to use for tallying up the execution costs
  -> Common.ExBudget
  -- ^ The resource budget which must not be exceeded during evaluation
  -> Common.ScriptForEvaluation
  -- ^ The script to evaluate
  -> Common.Data
  -- ^ The @ScriptContext@ argument to the script
  -> (Common.LogOutput, Either Common.EvaluationError Common.ExBudget)
evaluateScriptRestricting mpv verbose ec budget s arg =
  Common.evaluateScriptRestricting thisLedgerLanguage mpv verbose ec budget s [arg]
