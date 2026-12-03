{-| Construct the default CEK runtimes. Inspect the optimized Core in
@MachineParameters.Default.A@ through @MachineParameters.Default.G@. -}
module PlutusCore.Evaluation.Machine.MachineParameters.Default where

import PlutusPrelude

import PlutusCore.Builtin
import PlutusCore.Default
import PlutusCore.Evaluation.Machine.CostModelInterface
import PlutusCore.Evaluation.Machine.ExBudgetingDefaults
import PlutusCore.Evaluation.Machine.MachineParameters
import UntypedPlutusCore.Evaluation.Machine.Cek

import Control.DeepSeq (force)
import Control.Monad.Except

-- | The semantics-variant-dependent part of 'MachineParameters'.
type DefaultMachineVariantParameters =
  MachineVariantParameters CekMachineCosts DefaultFun (CekValue DefaultUni DefaultFun ())

{-| 'MachineParameters' instantiated at CEK-machine-specific types and default builtins.
Encompasses everything we need for evaluating a UPLC program with default builtins using the CEK
machine. -}
type DefaultMachineParameters =
  MachineParameters CekMachineCosts DefaultFun (CekValue DefaultUni DefaultFun ())

{- Note [Inlining meanings of builtins]
It's vitally important to inline the 'toBuiltinMeaning' method of a set of built-in functions as
that allows GHC to look under lambdas and completely optimize multiple abstractions away.

The production and benchmarking paths dispatch once on the semantics variant. Each
variant module instantiates 'defaultBuiltinMeaning' with a concrete semantics variant
and a selector for its Haskell costing templates. Inlining both into the runtime lets
GHC specialize the denotation, the builtin argument representations and the CPU and
memory formulas together. The numerical coefficients come from the ledger parameter
map at runtime initialization. Arbitrary caller-supplied 'BuiltinCostModel's use the
generic 'toBuiltinMeaning' instance.

Note that a combination of @INLINABLE@ + 'inline' does not result in proper inlining for whatever
reason. It has to be @INLINE@ (and we add 'inline' on top of that for some additional reliability
as we did have cases where sticking 'inline' on something that already had @INLINE@ would fix
inlining).
-}

{-| Produce a 'DefaultMachineParameters' for each of the given semantics variants.
The 'CostModelParams' argument is used to update the costing parameters returned by
'cekCostModelForVariant' for each of the semantics variants.

Whenever you need to evaluate UPLC in a performance-sensitive manner (e.g. in the production,
for benchmarking, for cost calibration etc), you MUST use this definition for creating a
'DefaultMachineParameters' and not any other. Changing this definition in absolutely any way,
however trivial, requires running the benchmarks and making sure that the resulting GHC Core is
still sensible. E.g. you switch the order of arguments -- you run the benchmarks and check the
Core; you move this definition as-is to a different file -- you run the benchmarks and check the
Core; you change how it's exported (implicitly as a part of a whole-module export or explicitly
as a single definition) -- you get the idea.

This function is very expensive, so its result needs to be cached if it's going to be used
multiple times. -}
mkMachineVariantParametersFor
  :: MonadError CostModelApplyError m
  => [BuiltinSemanticsVariant DefaultFun]
  -> CostModelParams
  -> m [(BuiltinSemanticsVariant DefaultFun, DefaultMachineVariantParameters)]
mkMachineVariantParametersFor semVars newCMP = do
  res <- for semVars $ \semVar -> (,) semVar <$> applyCostModelParamsForVariant semVar newCMP
  -- Force all thunks to pay the cost of creating machine parameters upfront. Doing it here saves
  -- us from doing that in every single benchmark runner.
  pure $! force res
