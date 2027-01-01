### Added

- The module `PlutusCore.Data.Decode` with `decodeDataFull` and `decodeDataPrefix`, a faster way of
  decoding `Data` that is not a part of something bigger. The former returns `Nothing` if anything
  follows after the `Data` object, the latter ignores it.
- `PlutusCore.Data` exports `decodeData` and `encodeData`, so that they can be used without the
  `Serialise` instance.

### Changed

- `Data` constants in scripts are decoded with `decodeDataPrefix`.
