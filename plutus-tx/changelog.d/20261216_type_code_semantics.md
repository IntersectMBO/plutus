### Changed

- `typeCode` and `typeCheckAgainst` take the source program's builtin semantics
  variant as their first argument.
- `fromBuiltinData` in the `FromData` instances always inlines its match on `Data`, so
  scripts that decode large derived types with it can use less CPU and be slightly larger.
