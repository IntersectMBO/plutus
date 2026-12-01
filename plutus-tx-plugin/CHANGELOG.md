
<a id='changelog-1.73.0.0'></a>
# 1.73.0.0 — 2026-11-30

## Added

- Plinth compilation stages are now reported among GHC's own phases under
  `-ddump-timings` (or `-v2`), with CPU time and allocation per stage. The new
  `force-timings` plugin option fully evaluates each stage's result before its
  timer stops, so lazy work is charged to the stage that produced it.

<a id='changelog-1.72.0.0'></a>
# 1.72.0.0 — 2026-10-15

## Fixed

- Fix compilation of `caseData` and `caseInteger` when GHC floats branch lists
  into named bindings, including V4 `ProposalProcedure` and `Committee` decoders.

- Fix sum-type decoding when targeting Plutus Core 1.1.0 by avoiding unsupported
  `case` expressions on `Data`.

<a id='changelog-1.71.0.0'></a>
# 1.71.0.0 — 2026-09-29

## Changed

- Plinth now targets Plutus Core 1.2.0 by default. Use `target-version=1.1.0`
  when compiling scripts for protocol versions before 12.

<a id='changelog-1.68.0.0'></a>
# 1.68.0.0 — 2026-08-21

## Changed

- Haskell unit is now compiled to built-in unit, instead of Scott/SOP unit.

<a id='changelog-1.67.0.0'></a>
# 1.67.0.0 — 2026-08-06

## Removed

- Removed the `BuiltinCasing` option for Plinth compiler flag `datatypes`.
  Use the `SumsOfProducts` option (which is the default) to enable builtin casing.

## Added

- Compilation support for the `multiIndexArray` builtin
  ([CIP-0156](https://cips.cardano.org/cip/CIP-0156)).

<a id='changelog-1.65.0.0'></a>
# 1.65.0.0 — 2026-05-21

## Added

- A new plugin flag `hoist-polymorphic-builtins` that controls whether to run the optimization
  that hoists forced polymorphic built-in functions (on by default).

## Changed

- `CannotParseValue` plugin-option parse error now carries a human-readable
  detail string instead of a placeholder `SomeTypeRep`. Errors produced by
  `plcParserOption` include the underlying parser error message (source
  position and explanation), so failures to parse option values are no
  longer reported as "into type Int".

<a id='changelog-1.64.0.0'></a>
# 1.64.0.0 — 2026-05-11

## Added

- `certify` plugin option to trigger Agda certificate generation for compiled
  Plutus scripts. Each certificate is written to a directory named
  `<package>_<module>-<hash>.agda-cert`, where `<hash>` is a random 6-char
  alphanumeric tag.
- `generateCertificate` top-level function that invokes the certifier with
  package and module names.

- Detailed error message for unsupported casing on Integer.

## Changed

- Improved error reporting for a few unsupported types: `Float`, `Double`,
  `Ratio`, `Text`, `ByteString`.

<a id='changelog-1.63.0.0'></a>
# 1.63.0.0 — 2026-05-01

## Removed

- Removed `PlutusTx.Plugin` and `plc`.
  Use `Plinth.Plugin` and `plinthc` instead.

<a id='changelog-1.62.0.0'></a>
# 1.62.0.0 — 2026-04-24

## Added

- Added a new plugin option `certified-opts-only` which disables those optimisation passes which are not certified to preserve the functional behavior of the original program.

## Changed

- The plugin now automatically inserts INLINEABLE pragmas.
  Requires compiling with `plinthc` or `plc` instead of `compile`.

<a id='changelog-1.61.0.0'></a>
# 1.61.0.0 — 2026-04-02

## Changed

- The plugin now automatically sets the `Strict` extension and the GHC flags mentioned
  in https://plutus.cardano.intersectmbo.org/docs/using-plinth/extensions-flags-pragmas.
  The `Strict` extension can be turned off using plugin flag `no-strict`.
  Requires compiling with `plinthc` or `plc` instead of `compile`.

## Fixed

- Fixed a 3-5x execution cost regression for `unsafeFromBuiltinData` on multi-constructor
  types when compiling in SumsOfProducts mode (the default). The `caseInteger` fallback
  now generates `equalsInteger`/`ifThenElse` chains instead of building a linked list at
  runtime.

<a id='changelog-1.60.0.0'></a>
# 1.60.0.0 — 2026-03-18

## Added

- Added `Plinth.Plugin`, which uses a `typeCheckResultAction` to preserve more
  source locations, resulting in clearer error messages.

## Changed

- Improved compilation error messages by making them more concise and including
  the relevant code snippet.

- Improved error reporting in the Plinth compiler for certain unsupported Haskell features.
  Requires compiling with `plinthc` or `plc` instead of `compile`.

<a id='changelog-1.58.0.0'></a>
# 1.58.0.0 — 2026-02-05

## Added

Added the compiler option `--cse-which-subterms` to control which terms the CSE pass of the UPLC simplifier considers

## Changed

- Improved "Cannot construct a value of type" error messages for opaque builtin types to explain stage violations and suggest moving where-bindings to top-level

<a id='changelog-1.55.0.0'></a>
# 1.55.0.0 — 2025-11-11

## Removed

- Removed the experimental compiler certification option temporarily due to ghc issues regarding the profiling build of `plutus-metatheory`.

## Changed

- Renamed 'Size' types functions to AstSize

<a id='changelog-1.54.0.0'></a>
# 1.54.0.0 — 2025-09-18

## Added

- Added the bls MSM built-in to plutus-core in #4255

<a id='changelog-1.53.0.0'></a>
# 1.53.0.0 — 2025-09-04

## Added

- During compilation, if a `Var` carries `SrcSpan`, the `SrcSpan` is added to the
  compilation trace. The effect can be seen both in the full compilation trace
  (via `dump-compilation-trace`), or in the error message when the compilation fails.

## Changed

- Compiliation will fail if `GADTs` or `PolyKinds` is used in the module. This is to providing better compilation error message. This also encourages clearer onchain/offchain separation by encouraging offchain components that uses `GADTs` or `PolyKinds` to be separated into a new module outside of onchain module.

<a id='changelog-1.47.0.0'></a>
# 1.47.0.0 — 2025-06-10

## Added

- Integrated the compiler certifier into the plugin. This feature can be accessed using the `certify` plugin option. Note that this is currently very experimental, and is released now mainly for testing purposes.

- Added support for `integerEq` into the plugin, enabling use of `(==) @Integer` and pattern matching on `Integer` type values.

<a id='changelog-1.46.0.0'></a>
# 1.46.0.0 — 2025-05-09

## Removed

- GHC 8.10 is no longer supported.  The supported GHC versions are 9.6 (primary), 9.8, and 9.10; `plutus-tx-plugin` is only supported on GHC 9.6.

## Fixed

- In some cases HEX-encoded string literals were not handled correctly,
  causing the "Use of fromString @ PlutusTx.Builtins.HasOpaque.BuiltinByteStringHex with inscrutable content" error.

<a id='changelog-1.44.0.0'></a>
# 1.44.0.0 — 2025-04-03

## Added

- Plinth compiler flag `inline-callsite-growth`, for setting the inlining threshold
  for callsites. 0 disables inlining a binding at a callsite if it increases the AST size;
  `n` allows inlining if the AST size grows by no more than `n`. Keep in mind that
  doing so does not mean the final program will be bigger, since inlining can often
  unlock further optimizations.

<a id='changelog-1.42.0.0'></a>
# 1.42.0.0 — 2025-03-04

## Changed

- Changed the default value of compiler flag `PlutusTx.Plugin:preserve-logging` to true.

- The Plinth compiler now inlines fixed point operators by default. This can be turned
  off by using `no-inline-fix` or `conservative-optimisation`.

- The Plinth inliner now inlines local bindings (in addition to top-level bindings)
  with `INLINE` pragmas.

- `AsData` now avoids creating strict dead bindings (which were previously created for
  unused fields).

<a id='changelog-1.38.0.0'></a>
# 1.38.0.0 — 2024-12-09

## Removed

- `instance IsString TokenName` as it wasn't compilable by the plutus-tx-plugin anyway.
- `instance IsString CurrencySymbol` as it wasn't compilable by the plutus-tx-plugin anyway.

## Added

- `instance IsString BuiltinByteStringUtf8` allows using string literals to construct UTF8-encoded `BuiltinByteString` values.

- `instance IsString BuiltinByteStringHex` allows using string literals to construct Base16-encoded (aka HEX) `BuiltinByteString` values.

<a id='changelog-1.37.0.0'></a>
# 1.37.0.0 — 2024-11-25

## Changed

- `BuiltinByteString` literals changed to avoid UTF8 encoding and now can represent bytes in the range 0-255 directly, e.g. `"\x00\x01\x02" :: BuiltinByteString` or `stringToBuiltinByteString "\0\42\255"`.

<a id='changelog-1.34.0.0'></a>
# 1.34.0.0 — 2024-09-09

## Added

- A compiler flag `simplifier-evaluate-builtins` that controls whether to run the simplifier pass that evaluates fully saturated builtins at compile time.

<a id='changelog-1.33.0.0'></a>
# 1.33.0.0 — 2024-08-22

## Added

- Enabled the draft modularExponentation builtin.

<a id='changelog-1.27.0.0'></a>
# 1.27.0.0 — 2024-04-30


<a id='changelog-1.26.0.0'></a>
# 1.26.0.0 — 2024-04-19

## Added

- Added two Plutus Tx compiler options, `preserve-logging` and `inline-constants`.
  Option `conservative-optimisation` implies (or negates) `relaxed-float-in`,
  `inline-constants` and `preserve-logging`, but previously only `relaxed-float-in` is
  a plugin option by itself.

## Fixed

- Compiler flag `simplifier-remove-dead-bindings` does what it should now.

<a id='changelog-1.25.0.0'></a>
# 1.25.0.0 — 2024-04-03

## Changed

- (&&) and (||) now short-circuit regardless of the GHC optimisations.

<a id='changelog-1.22.0.0'></a>
# 1.22.0.0 — 2024-02-21

## Added

- Added `ByteStringToInteger` and `IntegerToByteString` builtins to the pluugin.

- added constant inlining to inlining optimisation passes

## Changed

- 'conservative-mode' now also turns off constant inlining

<a id='changelog-1.19.0.0'></a>
# 1.19.0.0 — 2023-12-23

- The group elements `bls12_381_G1_zero` and `bls12_381_G1_generator` have been replaced with bytestrings called `bls12_381_G1_compressed_zero` and `bls12_381_G1_compressed generator`, and similarly for `bls12_381_G2_zero` and `bls12_381_G2_generator`.  PlutusTx scripts should apply `bls12_381_G2_uncompress` or `bls12_381_G2_uncompress` to the compressed versions to recover the group elements.

<a id='changelog-1.18.0.0'></a>
# 1.18.0.0 — 2023-12-06

## Added

- A more informative error message when the plugin encounters a literal range.

## Changed

- Updated the Plutus Tx compiler to make the "Unsupported feature: Cannot case on a value on type"
  error happen less often (if not eliminating it entirely).

<a id='changelog-1.13.0.0'></a>
# 1.13.0.0 — 2023-09-15

## Added

- Better support for `RuntimeRep`-polymorphic code. In particular, this means we can
  now handle the code that GHC generates for pattern synonyms.

<a id='changelog-1.11.0.0'></a>
# 1.11.0.0 — 2023-08-24

## Added

- Add a new PlutusTx compiler option, `dump-compilation-trace`. It can be used to dump
  the full trace of compiling GHC `CoreExpr`s into PIR `Term`s for debugging.

## Fixed

- The plugin could generate exponentially large code from nested pattern matches with many default cases.
  This could happen when using pattern synonyms. This no longer happens.

<a id='changelog-1.8.0.0'></a>
# 1.8.0.0 — 2023-06-22

## Added

- New built-in types and functions for BLS12-381 operations.

<a id='changelog-1.7.0.0'></a>
# 1.7.0.0 — 2023-05-22

## Added

- GHC 9.6 support

<a id='changelog-1.6.0.0'></a>
# 1.6.0.0 — 2023-05-04

## Added

- `target-version` option that allows you to choose the target PLC version for the generated code.

<a id='changelog-1.3.0.0'></a>
# 1.3.0.0 — 2023-03-08

## Added

- `INLINE` pragmas from Haskell source are now propagated to Plutus IR, so they are guaranteed to be inlined.
