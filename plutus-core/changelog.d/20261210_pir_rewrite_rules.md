### Changed

- `defaultUniRewriteRules` now takes a `BuiltinsInfo` argument. Pass `def` for the previous behaviour.
- Renamed `getDefTypeCheckConfig` to `defTypeCheckConfig` in PLC and PIR. Use
  `PlutusCore.getTypeCheckConfig` to supply a builtin semantics variant.
