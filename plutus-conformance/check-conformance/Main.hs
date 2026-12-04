{-| Check a tree of conformance cases produced by @generate-conformance-tests@.

The program walks the directory and checks each case with the same evaluator and
golden comparison as the checked-in conformance suite, in either textual or Flat
format.  Unlike a tasty-based runner, it does not build a tree of tests in
memory: cases are discovered and checked one at a time, so memory use does not
grow with the number of cases.  Each case is evaluated once and that single
result is used for both the output and the budget check.

Usage: check-conformance DIR [--format flat|uplc] [--no-budgets] [--filter TEXT] -}
module Main (main) where

import PlutusConformance.CekEvaluator (mkCekEvaluator)
import PlutusConformance.Common
  ( Format (..)
  , UplcEvaluator (..)
  , UplcEvaluatorFun
  , UplcProg
  , compareAlphaEq
  , formatExtension
  , getExpectedProg
  , getTestedValue
  )
import PlutusCore.Evaluation.Machine.CostModelInterface (CostModelParams)
import PlutusCore.Evaluation.Machine.ExBudget (ExBudget)
import PlutusCore.Evaluation.Machine.ExBudgetingDefaults (defaultCostModelParamsForTesting)
import PlutusPrelude (display)
import UntypedPlutusCore.Evaluation.Machine.Cek (runCekNoEmit)

import Control.Exception (IOException, displayException, try)
import Control.Monad (filterM, forM_, when)
import Data.IORef (IORef, modifyIORef', newIORef, readIORef)
import Data.List (isInfixOf, isPrefixOf)
import Data.Maybe (fromJust)
import Data.Text qualified as T
import Data.Text.IO qualified as TIO
import Data.Time.Clock (diffUTCTime, getCurrentTime)
import System.Directory (doesDirectoryExist, doesFileExist, listDirectory)
import System.Environment (getArgs)
import System.Exit (ExitCode (..), exitWith)
import System.FilePath (makeRelative, takeExtension, takeFileName, (<.>), (</>))
import System.IO (BufferMode (LineBuffering), hPutStrLn, hSetBuffering, stderr, stdout)
import Text.Printf (printf)

data Options = Options
  { optRoot :: FilePath
  , optFormat :: Format
  , optCheckBudgets :: Bool
  , optFilter :: Maybe String
  }

data Counts = Counts
  { countPassed :: !Int
  , countFailed :: !Int
  }

data CheckKind = EvaluationCheck | BudgetCheck

main :: IO ()
main = do
  hSetBuffering stdout LineBuffering
  opts <- parseArgs =<< getArgs
  start <- getCurrentTime
  let params = fromJust defaultCostModelParamsForTesting
      evaluator = costingEvaluator (mkCekEvaluator runCekNoEmit) params
  counts <- newIORef (Counts 0 0)
  walk opts evaluator counts False (optRoot opts)
  Counts passed failed <- readIORef counts
  end <- getCurrentTime
  let total = passed + failed
      elapsed = realToFrac (diffUTCTime end start) :: Double
  if failed == 0
    then printf "All %d tests passed (%.2fs)\n" total elapsed
    else printf "%d out of %d tests failed (%.2fs)\n" failed total elapsed
  when (failed /= 0) $ exitWith (ExitFailure 1)

{-| The evaluator produced by 'mkCekEvaluator'.  We always use the costing
variant so that the result and the budget come from the same evaluation. -}
costingEvaluator
  :: UplcEvaluator
  -> CostModelParams
  -> UplcEvaluatorFun (UplcProg, ExBudget)
costingEvaluator (UplcEvaluatorWithCosting f) = f
costingEvaluator (UplcEvaluatorWithoutCosting _) =
  error "check-conformance: the evaluator must produce costs"

{-| Directories under which no `.flat` input files are expected, matching
`PlutusConformance.Common.discoverTests`. -}
dirsWithNoFlatFiles :: [FilePath]
dirsWithNoFlatFiles =
  [ "test-cases/uplc/evaluation/builtin/parser"
  , "test-cases/uplc/evaluation/term/parser"
  ]

{-| Walk the tree depth-first, checking leaves as they are found.  Only the
current directory's entries and the recursion stack are retained. -}
walk
  :: Options
  -> UplcEvaluatorFun (UplcProg, ExBudget)
  -> IORef Counts
  -> Bool
  -> FilePath
  -> IO ()
walk opts evaluator counts flatNotExpected dir = do
  children <- listDirectory dir
  subdirs <- filterM (doesDirectoryExist . (dir </>)) children
  let flatNotExpected' = flatNotExpected || dir `elem` dirsWithNoFlatFiles
  if null subdirs
    then checkLeaf opts evaluator counts flatNotExpected' dir children
    else forM_ subdirs $ \child ->
      walk opts evaluator counts flatNotExpected' (dir </> child)

checkLeaf
  :: Options
  -> UplcEvaluatorFun (UplcProg, ExBudget)
  -> IORef Counts
  -> Bool
  -> FilePath
  -> [FilePath]
  -> IO ()
checkLeaf opts evaluator counts flatNotExpected dir children = do
  let ext = formatExtension (optFormat opts)
      expectedInputFile = takeFileName dir <.> ext
      extension = '.' : ext
  inputFiles <-
    filterM
      (doesFileExist . (dir </>))
      [c | c <- children, takeExtension c == extension]
  case inputFiles of
    [] ->
      if optFormat opts == Flat && flatNotExpected
        then pure ()
        else die ("Input file " ++ expectedInputFile ++ " missing in " ++ dir)
    (_ : _ : _) -> die ("More than one ." ++ ext ++ " file in " ++ dir)
    [inputFile]
      | inputFile /= expectedInputFile ->
          die
            ( "Found file "
                ++ inputFile
                ++ " in directory "
                ++ dir
                ++ " (expected "
                ++ expectedInputFile
                ++ ")"
            )
      | otherwise -> checkCase opts evaluator counts dir

checkCase
  :: Options
  -> UplcEvaluatorFun (UplcProg, ExBudget)
  -> IORef Counts
  -> FilePath
  -> IO ()
checkCase opts evaluator counts dir = do
  let root = optRoot opts
      label = makeRelative root dir
      fmt = optFormat opts
      name = takeFileName dir
      inputFile = dir </> name <.> formatExtension fmt
      expectedResultFile = inputFile <.> "expected"
      expectedBudgetFile = dir </> name <.> "budget" <.> "expected"
  if not (maybe True (\text -> text `isInfixOf` label) (optFilter opts))
    then pure ()
    else do
      expectedResult <- tryIO (getExpectedProg fmt expectedResultFile)
      tested <- tryIO (getTestedValue fmt evaluator inputFile)
      case tested of
        Left err -> do
          let message = displayException err
          record root counts EvaluationCheck dir (Just message)
          when (optCheckBudgets opts) $
            record root counts BudgetCheck dir (Just ("could not evaluate the input: " ++ message))
        Right testedValue -> do
          case expectedResult of
            Left err -> record root counts EvaluationCheck dir (Just (displayException err))
            Right expected ->
              record root counts EvaluationCheck dir (compareAlphaEq expected (fmap fst testedValue))
          when (optCheckBudgets opts) $ do
            expectedBudget <- tryIO (TIO.readFile expectedBudgetFile)
            case expectedBudget of
              Left err -> record root counts BudgetCheck dir (Just (displayException err))
              Right expected ->
                let actual = case testedValue of
                      Left err -> err
                      Right (_, budget) -> display budget
                    failure =
                      if actual == expected
                        then Nothing
                        else
                          Just $
                            "expected budget:\n"
                              <> T.unpack expected
                              <> "\nbut got:\n"
                              <> T.unpack actual
                 in record root counts BudgetCheck dir failure

tryIO :: IO a -> IO (Either IOException a)
tryIO = try

record :: FilePath -> IORef Counts -> CheckKind -> FilePath -> Maybe String -> IO ()
record root counts kind dir failure =
  case failure of
    Nothing -> modifyIORef' counts $ \c -> c {countPassed = countPassed c + 1}
    Just message -> do
      modifyIORef' counts $ \c -> c {countFailed = countFailed c + 1}
      putStrLn $ "FAIL " <> makeRelative root dir <> " (" <> kindName kind <> ")"
      putStrLn message

kindName :: CheckKind -> String
kindName EvaluationCheck = "evaluation"
kindName BudgetCheck = "budget"

parseArgs :: [String] -> IO Options
parseArgs = go Nothing Flat True Nothing
  where
    go root fmt budgets filt [] =
      case root of
        Nothing -> usage
        Just dir -> pure (Options dir fmt budgets filt)
    go root fmt budgets filt (arg : rest) =
      case arg of
        "-h" -> usageSuccess
        "--help" -> usageSuccess
        "--format" -> case rest of
          (value : rest') -> do
            fmt' <- parseFormat value
            go root fmt' budgets filt rest'
          [] -> usage
        "--no-budgets" -> go root fmt False filt rest
        "--filter" -> case rest of
          (value : rest') -> go root fmt budgets (Just value) rest'
          [] -> usage
        _
          | "-" `isPrefixOf` arg -> die ("unknown option: " ++ arg)
          | otherwise -> case root of
              Nothing -> go (Just arg) fmt budgets filt rest
              Just _ -> die ("unexpected argument: " ++ arg)

parseFormat :: String -> IO Format
parseFormat "flat" = pure Flat
parseFormat "uplc" = pure Textual
parseFormat "textual" = pure Textual
parseFormat other = die ("unknown format: " ++ other)

usage :: IO a
usage = usageWith (ExitFailure 2)

usageSuccess :: IO a
usageSuccess = usageWith ExitSuccess

usageWith :: ExitCode -> IO a
usageWith code = do
  hPutStrLn
    stderr
    "usage: check-conformance <DIR> [--format flat|uplc] [--no-budgets] [--filter TEXT]"
  hPutStrLn stderr "  <DIR> is a tree produced by generate-conformance-tests"
  hPutStrLn stderr "  --format selects the input files (default: flat)"
  hPutStrLn stderr "  --no-budgets skips the budget comparisons"
  hPutStrLn stderr "  --filter TEXT only checks cases whose path contains TEXT"
  exitWith code

die :: String -> IO a
die message = do
  hPutStrLn stderr ("check-conformance: " ++ message)
  exitWith (ExitFailure 2)
