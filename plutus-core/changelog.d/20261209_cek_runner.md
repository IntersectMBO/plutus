### Changed

The new `PlutusCore.Default.Cek` module specializes the CEK machine at `restricting`
for `DefaultUni` and any set of built-in functions. Every call to `runCekDeBruijn`
at these types is guaranteed to use the same optimized loop, with the restricting mode's
spend function inlined, even through a polymorphic `RunCek` constraint.

`runCekDeBruijn` is now a method of the `RunCek` class, exported by
`UntypedPlutusCore.Evaluation.Machine.Cek`:

```haskell
class RunCek cost uni where
  runCekDeBruijn
    :: InitBudgeting cost uni fun
    => MachineParameters CekMachineCosts fun (CekValue uni fun ann)
    -> ExBudgetMode cost uni fun
    -> EmitterMode uni fun
    -> Term NamedDeBruijn uni fun ann
    -> CekReport cost NamedDeBruijn uni fun
```

Calling `runCekDeBruijn` with a polymorphic `cost` now requires both
`RunCek cost uni` and `InitBudgeting cost uni fun`. For example, this is how the signature of
`evaluateTerm` changed in `PlutusLedgerApi.Common.Eval`:

```diff
 evaluateTerm
-  :: UPLC.ExBudgetMode cost DefaultUni DefaultFun
+  :: (UPLC.RunCek cost DefaultUni, UPLC.InitBudgeting cost DefaultUni DefaultFun)
+  => UPLC.ExBudgetMode cost DefaultUni DefaultFun
   -> MajorProtocolVersion
   -> ...
```
