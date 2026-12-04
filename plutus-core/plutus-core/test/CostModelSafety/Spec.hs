{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}

{-| Tests to make sure that all of the CEK costs are positive and that no
builtins have a costing function which is identically zero.  During the
implementation of a new builtin it may be necessary to add a temporary costing
function. It's tempting to make such a function return 0 for all inputs, but
this might allow the builtin to be used for free on a testnet (for example)
which might be confusing. We try to encourage the use of a default costing
function which is maximally expensive, but the implementer might miss that.
It's still possible to provide a costing function which is unrealistically
cheap, but it would be difficult to spot that automatically.  Here we check that
the costing functions for each builtin are nonzero at a single point, and we do
this by running the function with a list of small arguments.  For CPU costs we
actually check that the cost is at least 1000 ExCPU and for memory costs we
check that the cost is strictly positive. -}
module CostModelSafety.Spec (test_costModelSafety)
where

import PlutusCore qualified as PLC
import PlutusCore.Builtin
import PlutusCore.Crypto.BLS12_381.G1 qualified as BLS12_381.G1
import PlutusCore.Crypto.BLS12_381.G2 qualified as BLS12_381.G2
import PlutusCore.Crypto.BLS12_381.Pairing qualified as BLS12_381.Pairing
import PlutusCore.Data (Data (..))
import PlutusCore.Default
import PlutusCore.Evaluation.Machine.BuiltinCostModel (BuiltinCostModel)
import PlutusCore.Evaluation.Machine.CostModelInterface
  ( CostModelApplyError
  , applyCostModelParams
  , extractCostModelParams
  )
import PlutusCore.Evaluation.Machine.ExBudget (ExBudget (ExBudget))
import PlutusCore.Evaluation.Machine.ExBudgetStream (ExBudgetStream (..), sumExBudgetStream)
import PlutusCore.Evaluation.Machine.ExBudgetingDefaults (cekCostModelForVariant)
import PlutusCore.Evaluation.Machine.ExMemoryUsage
  ( DataNodeCount
  , IntegerCostedLiterally
  , NumBytesCostedAsNumWords
  , TextCostedByByteLength
  , ValueMaxDepth
  , ValueOuterDepth
  , ValueOuterSize
  , ValueTotalSize
  )
import PlutusCore.Evaluation.Machine.MachineParameters
  ( CostModel (..)
  , builtinsRuntime
  , machineCosts
  )
import PlutusCore.Evaluation.Machine.MachineParameters.Default (mkMachineVariantParametersFor)
import PlutusCore.Value (Value)
import PlutusCore.Value qualified as Value
import UntypedPlutusCore.Evaluation.Machine.Cek (CekValue (VCon))
import UntypedPlutusCore.Evaluation.Machine.Cek.CekMachineCosts
  ( CekMachineCosts
  , CekMachineCostsBase (..)
  )

import Control.Exception (evaluate)
import Control.Monad (forM_)
import Data.ByteString qualified as BS
import Data.Functor.Identity (Identity (..))
import Data.Kind qualified as GHC (Type)
import Data.List.Extra (enumerate)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Vector.Strict (Vector)
import Data.Vector.Strict qualified as Vector
import Data.Word
  ( Word64
  , Word8
  )
import GHC.Natural
import System.Mem.StableName (makeStableName)
import Test.Tasty
  ( TestTree
  , testGroup
  )
import Test.Tasty.HUnit
  ( Assertion
  , assertBool
  , assertEqual
  , assertFailure
  , testCase
  )
import Type.Reflection
  ( TypeRep
  , eqTypeRep
  , typeRep
  , (:~~:) (..)
  , pattern App
  )

-- Machine costs
checkBudget :: Identity ExBudget -> Assertion
checkBudget (Identity (ExBudget cpu mem)) = do
  assertBool "exBudgetCPU  <= 0 in CEK machine costs" $ cpu > 0
  assertBool "exBudgetMemory <= 0 in CEK machine costs" $ mem > 0

-- Check that the machine costs are all strictly positive.  All of the fields are matched explicitly
-- to make sure that we don't forget any new ones that get added.
testMachineCostModel :: CekMachineCosts -> Assertion
testMachineCostModel
  ( CekMachineCostsBase
      cekStartupBudget
      cekVarBudget
      cekConstBudget
      cekLamBudget
      cekDelayBudget
      cekForceBudget
      cekApplyBudget
      cekBuiltinBudget
      cekConstrBudget
      cekCaseBudget
    ) = do
    checkBudget cekStartupBudget
    checkBudget cekVarBudget
    checkBudget cekConstBudget
    checkBudget cekLamBudget
    checkBudget cekDelayBudget
    checkBudget cekForceBudget
    checkBudget cekApplyBudget
    checkBudget cekBuiltinBudget
    checkBudget cekConstrBudget
    checkBudget cekCaseBudget

-- Builtin costs

{- Much of the code here is based on Evaluation.Spec and
   PlutusCore.Generators.Hedgehog.Builtin.  The tests are complicated by the
   fact that the builtin meaning selects its own costing function. The models
   end up in the `BuiltinMeanings` and we can't access them directly and feed
   them suitable input sizes: instead we have to manufacture terms containing
   constants of the desired sizes and feed them to the denotation of the
   builtin.  The evaluation cost is calculated before the function is evaluated,
   so we still get sensible costs even if we get an evaluation failure (eg, due
   to division by zero).
-}

data SomeConst uni = forall a. uni `HasTermLevel` a => SomeConst a

smallConstant :: forall (a :: GHC.Type). TypeRep a -> SomeConst DefaultUni
smallConstant tr
  | Just HRefl <- eqTypeRep tr (typeRep @()) = SomeConst ()
  | Just HRefl <- eqTypeRep tr (typeRep @Integer) = SomeConst (0 :: Integer)
  | Just HRefl <- eqTypeRep tr (typeRep @Natural) = SomeConst (0 :: Integer)
  | Just HRefl <- eqTypeRep tr (typeRep @Int) = SomeConst (0 :: Integer)
  | Just HRefl <- eqTypeRep tr (typeRep @Word8) = SomeConst (0 :: Integer)
  | Just HRefl <- eqTypeRep tr (typeRep @Word64) = SomeConst (0 :: Integer)
  | Just HRefl <- eqTypeRep tr (typeRep @NumBytesCostedAsNumWords) = SomeConst (0 :: Integer)
  | Just HRefl <- eqTypeRep tr (typeRep @IntegerCostedLiterally) = SomeConst (0 :: Integer)
  | Just HRefl <- eqTypeRep tr (typeRep @CInteger) = SomeConst (0 :: Integer)
  | Just HRefl <- eqTypeRep tr (typeRep @Bool) = SomeConst False
  | Just HRefl <- eqTypeRep tr (typeRep @BS.ByteString) = SomeConst $ BS.pack []
  | Just HRefl <- eqTypeRep tr (typeRep @CByteString) = SomeConst $ BS.pack []
  | Just HRefl <- eqTypeRep tr (typeRep @Text) = SomeConst ("" :: Text)
  | Just HRefl <- eqTypeRep tr (typeRep @TextCostedByByteLength) = SomeConst ("" :: Text)
  | Just HRefl <- eqTypeRep tr (typeRep @Data) = SomeConst $ I 0
  | Just HRefl <- eqTypeRep tr (typeRep @DataNodeCount) = SomeConst $ I 0
  | Just HRefl <- eqTypeRep tr (typeRep @BLS12_381.G1.Element) =
      SomeConst $ BLS12_381.G1.offchain_zero
  | Just HRefl <- eqTypeRep tr (typeRep @BLS12_381.G2.Element) =
      SomeConst $ BLS12_381.G2.offchain_zero
  | Just HRefl <- eqTypeRep tr (typeRep @BLS12_381.Pairing.MlResult) =
      SomeConst $
        BLS12_381.Pairing.millerLoop
          BLS12_381.G1.offchain_zero
          BLS12_381.G2.offchain_zero
  | Just HRefl <- eqTypeRep tr (typeRep @Value) = SomeConst Value.empty
  | Just HRefl <- eqTypeRep tr (typeRep @ValueTotalSize) = SomeConst Value.empty
  | Just HRefl <- eqTypeRep tr (typeRep @ValueMaxDepth) = SomeConst Value.empty
  | Just HRefl <- eqTypeRep tr (typeRep @ValueOuterSize) = SomeConst Value.empty
  | Just HRefl <- eqTypeRep tr (typeRep @ValueOuterDepth) = SomeConst Value.empty
  | trPair `App` tr1 `App` tr2 <- tr
  , Just HRefl <- eqTypeRep trPair (typeRep @(,)) =
      case (smallConstant tr1, smallConstant tr2) of
        (SomeConst c1, SomeConst c2) -> SomeConst (c1, c2)
  | trList `App` trElem <- tr
  , Just HRefl <- eqTypeRep trList (typeRep @[]) =
      case smallConstant trElem of
        SomeConst c -> SomeConst ([] `asTypeOf` [c])
  | trArray `App` trElem <- tr
  , Just HRefl <- eqTypeRep trArray (typeRep @Vector) =
      case smallConstant trElem of
        SomeConst c -> SomeConst (Vector.fromList ([] `asTypeOf` [c]))
  | trSomeConstant `App` _ `App` trEl <- tr
  , Just HRefl <- eqTypeRep trSomeConstant (typeRep @SomeConstant) =
      smallConstant trEl
  | trLastArg `App` _ `App` trY <- tr
  , Just HRefl <- eqTypeRep trLastArg (typeRep @LastArg) =
      smallConstant trY
  | trTyVarRep `App` _ <- tr
  , Just HRefl <- eqTypeRep trTyVarRep (typeRep @(TyVarRep @GHC.Type)) =
      -- In the current implementation, all type variables are instantiated
      -- to `Integer` (TODO: change this?).
      smallConstant $ typeRep @Integer
  | otherwise =
      error $
        "smallConstant: I don't know how to generate constants of type " <> show tr

{-| Return a trivial constant or an n-ary function returning a trivial constant, depending on the
given 'TypeRep'. -}
smallTerm
  :: forall (a :: GHC.Type)
   . KnownTypeAst PLC.TyName DefaultUni a
  => TypeRep a
  -> PLC.Term PLC.TyName PLC.Name DefaultUni PLC.DefaultFun ()
smallTerm tr0 = go (toTypeAst tr0) tr0
  where
    go
      :: forall (b :: GHC.Type) fun
       . PLC.Type PLC.TyName DefaultUni ()
      -> TypeRep b
      -> PLC.Term PLC.TyName PLC.Name DefaultUni fun ()
    go sch tr
      | trOpaque `App` _ `App` trEl <- tr
      , Just HRefl <- eqTypeRep trOpaque (typeRep @Opaque) =
          go sch trEl
    go (PLC.TyFun _ dom cod) tr
      | trFun `App` _ `App` trCod <- tr
      , Just HRefl <- eqTypeRep trFun (typeRep @(->)) =
          PLC.LamAbs () (PLC.Name "_" (PLC.Unique 0)) dom $ go cod trCod
    go _ tr = case smallConstant tr of
      SomeConst x -> PLC.Constant () (PLC.someValue x)

type Term = PLC.Term PLC.TyName PLC.Name DefaultUni DefaultFun ()

type family Head a where
  Head (x ': xs) = x

-- | Generate value arguments to a builtin function based on its `TypeScheme`.
genArgs
  :: BuiltinSemanticsVariant DefaultFun
  -> DefaultFun
  -> [Term]
genArgs semvar bn = case meaning of
  BuiltinMeaning tySch _ _ -> go tySch
    where
      go :: forall args res. TypeScheme Term args res -> [Term]
      go = \case
        TypeSchemeResult -> []
        TypeSchemeArrow sch -> smallTerm (typeRep @(Head args)) : go sch
        TypeSchemeAll _ sch -> go sch
  where
    meaning :: BuiltinMeaning Term (CostingPart DefaultUni DefaultFun)
    meaning = toBuiltinMeaning semvar bn

-- | Inspect the stream before forcing the result, including for failing builtins.
builtinBudget :: [val] -> BuiltinRuntime val -> ExBudgetStream
builtinBudget [] (BuiltinCostedResult budgets _) = budgets
builtinBudget (arg : args) (BuiltinExpectArgument next) = builtinBudget args (next arg)
builtinBudget args (BuiltinExpectForce next) = builtinBudget args next
builtinBudget _ _ = error "Wrong number of builtin arguments"

-- FIXME (https://github.com/IntersectMBO/plutus-private/issues/1733):
-- this doesn't work in some cases: for example if we have a costing
-- function 10-2*size we'll only test it on for a small value of size (0 or 1)
-- so we won't spot that it can give you a negative result.  We do want to check
-- small sizes, but we should also check larger ones.
testCosts
  :: BuiltinSemanticsVariant DefaultFun
  -> BuiltinsRuntime DefaultFun Term
  -> DefaultFun
  -> TestTree
testCosts semvar runtimes bn =
  let args0 = genArgs semvar bn
      runtime0 = lookupBuiltin bn runtimes

      ExBudget cpuUsage memUsage = sumExBudgetStream $ builtinBudget args0 runtime0
   in testCase (show bn) $ do
        -- Every builtin is expected to have a CPU cost of at least 1000 ExCPU (~ 1
        -- ns).  There's code in models.R which is supposed to ensure this.
        assertBool ("CPU cost < 1000 in " ++ show bn) $ cpuUsage >= 1000
        -- Some memory usage functions return 0 for inputs of size zero, but this
        -- should be OK since there should never be any inputs of size zero.
        assertBool ("Memory usage <= 0 in " ++ show bn) $ memUsage > 0

testBuiltinCostModel :: BuiltinSemanticsVariant DefaultFun -> BuiltinCostModel -> [TestTree]
testBuiltinCostModel semvar model =
  {- The next line is where toBuiltinsRuntime might ignore what's in the model and
     supply its own costing function (see the comment at the top of the file). -}
  let runtimes = toBuiltinsRuntime semvar model
   in map (testCosts semvar runtimes) (enumerate @DefaultFun)

-- Give every parameter a distinct value, so a lookup using a neighboring
-- builtin's key or a hardcoded default is observable in the charged budgets.
testSpecializedCosts :: BuiltinSemanticsVariant DefaultFun -> Assertion
testSpecializedCosts variant = do
  let model = cekCostModelForVariant variant
  defaults <- maybe (assertFailure "Missing default parameters") pure (extractCostModelParams model)
  forM_ ["unknown-cost", "addInteger-cpu-type"] $ \invalidKey -> do
    let invalid = Map.singleton invalidKey 1
    assertEqual
      (show invalidKey)
      (() <$ applyCostModelParams model invalid :: Either CostModelApplyError ())
      (() <$ mkMachineVariantParametersFor [variant] invalid)
  let allOverrides = Map.fromAscList $ zip (Map.keys defaults) [101 ..]
  forM_ [mempty, Map.filter even allOverrides, allOverrides] $ \overrides -> do
    updated <- either (assertFailure . show) pure (applyCostModelParams model overrides)
    variants <- either (assertFailure . show) pure (mkMachineVariantParametersFor [variant] overrides)
    case variants of
      [(_, parameters)] -> do
        assertEqual "CEK parameters" (_machineCostModel updated) (machineCosts parameters)
        let reference = toBuiltinsRuntime variant (_builtinCostModel updated)
            check builtin args = do
              let costs runtime = chunks $ builtinBudget args (lookupBuiltin builtin runtime)
              assertEqual (show builtin) (costs reference) (costs (builtinsRuntime parameters))
        forM_ (enumerate @DefaultFun) $ \builtin ->
          traverse constantValue (genArgs variant builtin) >>= check builtin
        -- Exercise both branches of the diagonal models and a multi-chunk Data cost.
        let integer :: Integer -> CekValue DefaultUni DefaultFun ()
            integer = VCon . PLC.someValue
            big = integer (2 ^ (256 :: Int))
            small = integer 1
        forM_ [DivideInteger, QuotientInteger, RemainderInteger, ModInteger] $ \builtin ->
          forM_ [[small, big], [big, small], [big, big]] (check builtin)
        let tree = VCon (PLC.someValue (List [I 1, List [I 2, I 3]]))
        check EqualsData [tree, tree]
      _ -> assertFailure "Expected parameters for one variant"
  where
    constantValue :: Term -> IO (CekValue DefaultUni DefaultFun ())
    constantValue (PLC.Constant _ c) = pure (VCon c)
    constantValue _ = assertFailure "Expected a constant builtin argument"
    chunks (ExBudgetLast x) = [x]
    chunks (ExBudgetCons x xs) = x : chunks xs

-- Keep the producer opaque so the optimizer cannot independently share its
-- results. Repeated lookups must get their sharing from the runtime table.
runtimeMeaning
  :: BuiltinSemanticsVariant DefaultFun -> DefaultFun -> BuiltinMeaning Term BuiltinCostModel
runtimeMeaning = toBuiltinMeaning
{-# OPAQUE runtimeMeaning #-}

testRuntimeSharing :: BuiltinSemanticsVariant DefaultFun -> BuiltinCostModel -> Assertion
testRuntimeSharing variant model = do
  let runtime = toTabulatedBuiltinsRuntimeWith (runtimeMeaning variant) model
      entryName fun = evaluate (lookupBuiltin fun runtime) >>= makeStableName
      builtins = enumerate @DefaultFun
  first <- traverse entryName builtins
  second <- traverse entryName (reverse builtins)
  forM_ (zip3 builtins first (reverse second)) $ \(fun, a, b) ->
    assertBool (show fun ++ " runtime was rebuilt on lookup") (a == b)

test_costModelSafety :: TestTree
test_costModelSafety =
  let mkTest semvar =
        let CostModel cekCosts builtinCosts = cekCostModelForVariant semvar
         in testGroup
              ("Cost model for " ++ show semvar)
              [ testCase "Machine costs" $ testMachineCostModel cekCosts
              , testCase "Polymorphic runtime shares entries" $ testRuntimeSharing semvar builtinCosts
              , testCase "Specialized costs with ledger overrides" $ testSpecializedCosts semvar
              , testGroup "Builtin costs" $ testBuiltinCostModel semvar builtinCosts
              ]
   in testGroup "Cost model safety test" $
        map mkTest $
          enumerate @(BuiltinSemanticsVariant DefaultFun)
