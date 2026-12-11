### Changed

- `defaultUniRewriteRules` now takes a `BuiltinsInfo` argument. Pass `def` for the previous behaviour.
- Renamed `getDefTypeCheckConfig` to `defTypeCheckConfig` in PLC and PIR. Use
  `PlutusCore.getTypeCheckConfig` to supply a kind checking configuration and a builtin semantics variant.
- `builtinMeaningsToTypes` now takes the kind checking configuration as its first argument.
