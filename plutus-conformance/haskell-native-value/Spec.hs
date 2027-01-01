module Main (main) where

import PlutusConformance.CekEvaluator (mkCekEvaluator)
import PlutusConformance.Common (runUplcEvalTestsAt)
import PlutusCore.Default (BuiltinSemanticsVariant (DefaultFunSemanticsVariantH))
import UntypedPlutusCore.Evaluation.Machine.Cek (runCekNoEmit)

main :: IO ()
main =
  runUplcEvalTestsAt
    "test-cases/uplc/native-value"
    (mkCekEvaluator DefaultFunSemanticsVariantH runCekNoEmit)
    (const False)
    (const False)
