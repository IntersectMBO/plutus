### Changed

The CEK runner now specializes on the budgeting mode, universe, and builtin set
through `RunCek mode uni fun`. On the ledger, `Restricting` inlines budget
updates into the evaluator. `Counting`, `Tallying`, and `MonoidalBudgeting cost`
have distinct types and share the default-builtins evaluator.

The existing mode constructors retain their names. Code that previously required
an explicit `ExBudgetMode cost uni fun` can use `toExBudgetMode`. A custom
builtin set can use the shared generic evaluator for every supported mode with
`instance CekBudgetMode mode MyFun => RunCek mode DefaultUni MyFun`.
