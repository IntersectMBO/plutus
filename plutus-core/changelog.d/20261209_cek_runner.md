### Changed

The CEK runner specializes on the cost type, universe, and builtin set through
`RunCek cost uni fun`. The default restricting evaluator inlines budget updates.
Both CEK machines accept `ExBudgetMode cost uni fun`, now an associated data family of `InitBudgeting`.

Custom budgeting modes define their configuration and initialize the per-run
spender and budget readers in their `InitBudgeting cost uni fun` instance.
`monoidalBudgeting` can be used to implement `initBudgeting` for a monoidal cost.
A custom builtin set can reuse the generic CEK evaluator with
`instance InitBudgeting cost DefaultUni MyFun => RunCek cost DefaultUni MyFun`.
