### Changed

The new `PlutusCore.Default.Cek` module specializes the CEK machine at `restricting`
for `DefaultUni` and `DefaultFun`, inlining the restricting mode's spend function
into the evaluation loop. Every call to `runCekDeBruijn` at these types is guaranteed
to use that optimized loop, even through a polymorphic `RunCek` constraint.

`runCekDeBruijn` is now a method of the `RunCek` class, exported by
`UntypedPlutusCore.Evaluation.Machine.Cek`:

```haskell
class InitBudgeting cost uni fun => RunCek cost uni fun where
  runCekDeBruijn
    :: MachineParameters CekMachineCosts fun (CekValue uni fun ann)
    -> ExBudgetMode cost uni fun
    -> EmitterMode uni fun
    -> Term NamedDeBruijn uni fun ann
    -> CekReport cost NamedDeBruijn uni fun
```

Calling `runCekDeBruijn` with a polymorphic `cost` now requires a
`RunCek cost uni fun` constraint. For example, this is how the signature of
`evaluateTerm` changed in `PlutusLedgerApi.Common.Eval`:

```diff
 evaluateTerm
-  :: UPLC.ExBudgetMode cost DefaultUni DefaultFun
+  :: UPLC.RunCek cost DefaultUni DefaultFun
+  => UPLC.ExBudgetMode cost DefaultUni DefaultFun
   -> MajorProtocolVersion
   -> ...
```
