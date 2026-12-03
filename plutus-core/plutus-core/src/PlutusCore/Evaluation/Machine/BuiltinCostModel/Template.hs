{-# LANGUAGE GADTs #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE RankNTypes #-}

module PlutusCore.Evaluation.Machine.BuiltinCostModel.Template where

import PlutusCore.Evaluation.Machine.BuiltinCostModel
import PlutusCore.Evaluation.Machine.CostModelInterface (CostModelParams)
import PlutusCore.Evaluation.Machine.CostingFun.Core (interpretTwoArgumentModel)
import PlutusCore.Evaluation.Machine.ExMemory (CostingInteger)

import Data.Int (Int64)
import Data.Map.Strict qualified as Map
import Data.SatInt (unsafeToSatInt)
import Data.Text (Text)

-- | Supply the ledger coefficients after selecting the builtin's static shape.
data CostingFunTemplate model where
  Costing
    :: CostModelFormula model => Text -> Arguments model -> Arguments model -> CostingFunTemplate model

-- The constructor and its arity are checked when a Haskell model is defined.
-- Coefficients are looked up when the selected model is instantiated.
data Arguments model where
  Constant :: (CostingInteger -> model) -> Int64 -> Arguments model
  Linear :: (OneVariableLinearFunction -> model) -> Int64 -> Int64 -> Arguments model
  Linear2 :: (TwoVariableLinearFunction -> model) -> Int64 -> Int64 -> Int64 -> Arguments model
  Quadratic :: (OneVariableQuadraticFunction -> model) -> Int64 -> Int64 -> Int64 -> Arguments model
  QuadraticXY
    :: (TwoVariableQuadraticFunction -> model)
    -> Int64
    -> Int64
    -> Int64
    -> Int64
    -> Int64
    -> Int64
    -> Int64
    -> Arguments model
  Interaction
    :: (TwoVariableWithInteractionFunction -> model) -> Int64 -> Int64 -> Int64 -> Int64 -> Arguments model
  ExpMod :: (ExpModCostingFunction -> model) -> Int64 -> Int64 -> Int64 -> Arguments model
  Subtracted :: (ModelSubtractedSizes -> model) -> Int64 -> Int64 -> Int64 -> Arguments model
  LinearOnDiagonal :: (ModelConstantOrLinear -> model) -> Int64 -> Int64 -> Int64 -> Arguments model
  Nested :: ((Text -> Int64 -> CostingInteger) -> Shape model) -> Arguments model

{-| The serialized model and its executable formula are two interpretations of
the same coefficients. Each consumer demands just one field. -}
data Shape model = Shape
  { modelData :: model
  , withFormula :: forall r. (Formula model -> r) -> r
  }

leaf :: CostModelFormula model => model -> Shape model
leaf model = Shape model $ \k -> model `seq` k (staticFormula model)
{-# INLINE leaf #-}

-- The continuation places the strict coefficient bindings outside the builtin
-- argument lambdas. Returning the two partially applied formulas here would
-- leave indirect calls to the CPU and memory functions in the builtin.
-- Prepare memory first. For a nested CPU formula (e.g. divideInteger), GHC
-- otherwise moves the memory coefficient lookups inside those lambdas.
withCostingFun
  :: CostingFunTemplate model
  -> (CostingFun (Formula model) -> r)
  -> CostModelParams
  -> r
withCostingFun template budget params = case instantiate template params of
  CostingFun cpu mem -> withFormula mem $ \runMem -> withFormula cpu $ \runCpu ->
    budget (CostingFun runCpu runMem)
{-# INLINE withCostingFun #-}

-- Fully applied during runtime initialization. Keep the map traversal out of
-- the unfolding of every coefficient and leave the static keys free to float.
coefficient :: CostModelParams -> Text -> Int64 -> CostingInteger
coefficient params key fallback = unsafeToSatInt $ Map.findWithDefault fallback key params
{-# OPAQUE coefficient #-}

-- A fully static key is shared by all runtimes for this variant.
costKey :: Text -> Text -> Text -> Text
costKey name resource suffix = name <> resource <> suffix
{-# OPAQUE costKey #-}

instantiate :: CostingFunTemplate model -> CostModelParams -> CostingFun (Shape model)
instantiate (Costing name cpu memory) params =
  let get resource suffix = coefficient params (costKey name resource suffix)
   in CostingFun (compile cpu (get "-cpu-arguments")) (compile memory (get "-memory-arguments"))
{-# INLINE instantiate #-}

compile
  :: CostModelFormula model => Arguments model -> (Text -> Int64 -> CostingInteger) -> Shape model
compile (Constant shape value) get = leaf (shape (get "" value))
compile (Linear shape intercept slope) get =
  leaf $
    shape $
      OneVariableLinearFunction (Intercept (get "-intercept" intercept)) (Slope (get "-slope" slope))
compile (Linear2 shape intercept slope1 slope2) get =
  leaf $
    shape $
      TwoVariableLinearFunction
        (Intercept (get "-intercept" intercept))
        (Slope (get "-slope1" slope1))
        (Slope (get "-slope2" slope2))
compile (Quadratic shape c0 c1 c2) get =
  leaf $
    shape $
      OneVariableQuadraticFunction
        (Coefficient0 (get "-c0" c0))
        (Coefficient1 (get "-c1" c1))
        (Coefficient2 (get "-c2" c2))
compile (QuadraticXY shape minCost c00 c10 c01 c20 c11 c02) get =
  leaf $
    shape $
      TwoVariableQuadraticFunction
        (get "-minimum" minCost)
        (Coefficient00 (get "-c00" c00))
        (Coefficient10 (get "-c10" c10))
        (Coefficient01 (get "-c01" c01))
        (Coefficient20 (get "-c20" c20))
        (Coefficient11 (get "-c11" c11))
        (Coefficient02 (get "-c02" c02))
compile (Interaction shape c00 c10 c01 c11) get =
  leaf $
    shape $
      TwoVariableWithInteractionFunction
        (Coefficient00 (get "-c00" c00))
        (Coefficient10 (get "-c10" c10))
        (Coefficient01 (get "-c01" c01))
        (Coefficient11 (get "-c11" c11))
compile (ExpMod shape c00 c11 c12) get =
  leaf $
    shape $
      ExpModCostingFunction
        (Coefficient00 (get "-coefficient00" c00))
        (Coefficient11 (get "-coefficient11" c11))
        (Coefficient12 (get "-coefficient12" c12))
compile (Subtracted shape intercept slope minSize) get =
  leaf $
    shape $
      ModelSubtractedSizes
        (Intercept (get "-intercept" intercept))
        (Slope (get "-slope" slope))
        (get "-minimum" minSize)
compile (LinearOnDiagonal shape offDiagonal intercept slope) get =
  leaf $
    shape $
      ModelConstantOrLinear
        (get "-constant" offDiagonal)
        (Intercept (get "-intercept" intercept))
        (Slope (get "-slope" slope))
compile (Nested child) get = child get
{-# INLINE compile #-}

diagonal
  :: (ModelConstantOrTwoArguments -> ModelTwoArguments)
  -> Int64
  -> Arguments ModelTwoArguments
  -> Arguments ModelTwoArguments
diagonal shape constantCost nested = Nested $ \get ->
  let child = compile nested (\suffix -> get ("-model-arguments" <> suffix))
      model = shape $ ModelConstantOrTwoArguments (get "-constant" constantCost) (modelData child)
   in Shape model $ \k -> withFormula child $ \runChild ->
        model `seq` k (interpretTwoArgumentModel id (const runChild) model)
{-# INLINE diagonal #-}
