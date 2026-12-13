### Changed

The CEK runner specializes on the cost type, universe, and builtin set through
`RunCek cost uni fun`. The default restricting evaluator inlines budget updates.
Both CEK machines accept `ExBudgetMode cost uni fun`, now an associated data family of `InitBudget`.

Custom budgeting modes define their configuration and initialize the per-run
spender and budget readers in their `InitBudget cost uni fun` instance.
`monoidalBudgeting` can be used to implement `initBudget` for a monoidal cost.
A custom builtin set can reuse the generic CEK evaluator with
`instance InitBudget cost DefaultUni MyFun => RunCek cost DefaultUni MyFun`.
