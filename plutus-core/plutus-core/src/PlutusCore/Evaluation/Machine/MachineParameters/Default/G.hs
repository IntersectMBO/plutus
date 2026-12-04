module PlutusCore.Evaluation.Machine.MachineParameters.Default.G (mkParameters, runtime) where

import PlutusCore.Builtin
import PlutusCore.Default
import PlutusCore.Evaluation.Machine.BuiltinCostModel (CostingFun, Formula)
import PlutusCore.Evaluation.Machine.BuiltinCostModel.Field (CostField, modelE)
import PlutusCore.Evaluation.Machine.BuiltinCostModel.Template
import PlutusCore.Evaluation.Machine.CostModelInterface
import PlutusCore.Evaluation.Machine.MachineParameters
import UntypedPlutusCore.Evaluation.Machine.Cek.Internal (CekValue)

import GHC.Exts (inline)

selectCost :: CostField model -> (CostingFun (Formula model) -> r) -> CostModelParams -> r
selectCost field budget params = withCostingFun (modelE field) budget params
{-# INLINE selectCost #-}

meaning :: HasMeaningIn DefaultUni val => DefaultFun -> BuiltinMeaning val CostModelParams
meaning fun = inline (defaultBuiltinMeaning selectCost DefaultFunSemanticsVariantG fun)
{-# INLINE meaning #-}

runtime :: HasMeaningIn DefaultUni val => CostModelParams -> BuiltinsRuntime DefaultFun val
runtime = toTabulatedBuiltinsRuntimeWith meaning
{-# INLINE runtime #-}

mkParameters
  :: Typeable ann
  => CekMachineCosts
  -> CostModelParams
  -> MachineVariantParameters CekMachineCosts DefaultFun (CekValue DefaultUni DefaultFun ann)
mkParameters costs params = MachineVariantParameters costs $ toBuiltinsRuntimeWith meaning params
