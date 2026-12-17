### Changed

- The `NFData` instance for `EvaluationContext` is now written by hand instead of derived, to avoid
  the deprecated `NFData (a -> b)` instance. Its behaviour is unchanged: the function fields are
  evaluated to WHNF and the other fields are fully evaluated.
