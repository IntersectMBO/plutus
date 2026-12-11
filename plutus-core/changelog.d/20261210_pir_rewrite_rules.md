### Changed

- Added `mkUniRewriteRules` for callers that supply their own `BuiltinsInfo`.
- Renamed `getDefTypeCheckConfig` to `defTypeCheckConfig` in PLC and PIR. Use
  `PlutusCore.getTypeCheckConfig` to supply a kind checking configuration and a builtin semantics variant.
- `builtinMeaningsToTypes` now takes the kind checking configuration as its first argument.
