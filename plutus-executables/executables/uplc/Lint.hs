module Lint (runLint) where

import Control.Lens ((^..))
import Data.List.NonEmpty qualified as NE
import Prettyprinter (indent)

import PlutusCore qualified as PLC
import PlutusCore.Executable.Common
import PlutusCore.Pretty (displayPlcSimple)
import PlutusPrelude
import UntypedPlutusCore (Program (..), Term (..), termSubtermsDeep)
import UntypedPlutusCore qualified as UPLC
import UntypedPlutusCore.Analysis.Usages (Usages, getUsageCount, termUsages)
import UntypedPlutusCore.MkUPlc (Def (..))
import UntypedPlutusCore.Transform.Inline (extractApps)

data Suggestion a = SuggestTerm (UplcTerm a) | SuggestText String

data Rule a = Rule
  { ruleSummary :: String
  , ruleNotes :: [String]
  , ruleMatch :: UplcTerm a -> Maybe (UplcTerm a, Suggestion a)
  }

rules :: Usages -> [Rule a]
rules usages = [ifToCase, inlineBinding usages]

ifToCase :: Rule a
ifToCase =
  Rule
    { ruleSummary = "Use casing on Boolean instead of ifThenElse."
    , ruleNotes =
        [ "Casing on the Boolean requires PLC version 1.1.0 or above."
        , "This may change program behavior unless the condition evaluates to a Boolean."
        , "ifThenElse is strict in both branches. Casing on Boolean evaluates only the selected branch."
        ]
    , ruleMatch = \case
        builtin@(Builtin _ PLC.IfThenElse) ->
          Just
            ( builtin
            , SuggestText
                "Use casing on the Boolean. The False branch comes first, and the optional True branch comes second."
            )
        _ -> Nothing
    }

inlineBinding :: Usages -> Rule a
inlineBinding usages =
  Rule
    { ruleSummary = "The binding is used at most once."
    , ruleNotes = ["This may change program behavior because UPLC evaluates applications by-value."]
    , ruleMatch = \app -> do
        (bindings, _) <- extractApps app
        -- termSubtermsDeep also visits each shorter application, so only
        -- the last binding is new.
        (Def (UPLC.UVarDecl _ name) _, _) <- NE.last <$> NE.nonEmpty bindings
        let binder = displayPlcSimple name
        message <- case getUsageCount name usages of
          0 -> Just $ "Drop the unused binding '" <> binder <> "'."
          1 -> Just $ "Inline '" <> binder <> "' at its only use."
          _ -> Nothing
        pure (app, SuggestText message)
    }

runLint :: Input -> Format -> IO ()
runLint inp fmt = do
  Program _ _ parsed <- readProgram fmt inp
  -- Rename to ensure binder uniqueness
  body <- PLC.runQuoteT $ PLC.rename parsed
  let rs = rules (termUsages body)
      findings =
        [ (found, rule, suggestion)
        | term <- body ^.. termSubtermsDeep
        , rule <- rs
        , Just (found, suggestion) <- [ruleMatch rule term]
        ]
  for_ findings $ \(found, rule, suggestion) -> do
    let location = if fmt == Textual then show (getAnn found) else show inp
    putStrLn $ location <> ": " <> ruleSummary rule
    putStrLn "Found:"
    let rendered = show . indent 2 $ prettyPrintByMode ReadableSimple found
    -- Truncate if the term is large
    putStrLn $ case splitAt 100 rendered of
      (prefix, []) -> prefix
      (prefix, _) -> prefix <> "..."
    putStrLn "Perhaps:"
    print $ indent 2 $ case suggestion of
      SuggestText message -> pretty message
      SuggestTerm term -> prettyPrintByMode Simple term
    for_ (ruleNotes rule) $ \note -> putStrLn ("Note: " <> note)
