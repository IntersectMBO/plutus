### Changed

- UPLC `Case` and CEK `FrameCases` now store branches in `Data.Primitive.Array.Array`
  instead of `Data.Vector.Vector`.
- `caseBuiltin` and `unCaserBuiltin` now take `Array#` branches instead of `Vector`.
