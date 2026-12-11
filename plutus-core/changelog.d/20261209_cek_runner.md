### Changed

The CEK runner specializes on the cost type, universe, and builtin set through
`RunCek cost uni fun`. The default restricting evaluator inlines budget updates.
Both CEK machines accept `ExBudgetMode cost uni fun`, now a data family.

Custom budgeting modes define a family instance and implement
`InitBudget cost uni fun` to initialize the per-run spender and budget readers.
`monoidalBudgeting` can be used to implement `initBudget` for a monoidal cost.
A custom builtin set can reuse the generic CEK evaluator with
`instance InitBudget cost DefaultUni MyFun => RunCek cost DefaultUni MyFun`.
