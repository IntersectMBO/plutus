### Changed

The CEK runner specializes on the cost type, universe, and builtin set through
`RunCek cost uni fun`. The initial cost and the cost in the evaluation report
have the same type. `RestrictingSt` inlines budget updates in the ledger
evaluator. `CountingSt`, `TallyingSt fun`, and `MonoidalBudgeting st fun` share
the default-builtins evaluator.

Use `monoidalBudget` to read a custom monoidal accumulator.
For an explicit `ExBudgetMode`, use
`runCekDeBruijnWithMode`.

A custom builtin set can use the shared evaluator for all its costs with
`instance CekBudgetMode cost MyFun => RunCek cost DefaultUni MyFun`.
