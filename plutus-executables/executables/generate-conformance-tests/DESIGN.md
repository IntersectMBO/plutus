# Design: generating Plutus conformance test cases from the builtin property tests

This document describes the design of `generate-conformance-tests`, the
prototype produced in response to [CPS-0034: Extending Plutus Core conformance
testing](https://github.com/cardano-foundation/CIPs/pull/1244), based mainly on
the comments of two GitHub contributors (`yHSJ` and `sierkov`).  It is intended
as a starting point for discussion and will be revised as the design is refined.

## 1. Background

The existing Plutus conformance suite in the [Plutus
repository](https://github.com/IntersectMBO/plutus) consists of hand-written
UPLC programs stored under
[plutus-conformance/test-cases](https://github.com/IntersectMBO/plutus/tree/master/plutus-conformance/test-cases/),
each with a recorded expected result and execution budget. Implementations of
Plutus Core use those files as a shared, implementation-independent source of
truth.

The builtin property tests in
[plutus-core](https://github.com/IntersectMBO/plutus/tree/master/plutus-core)
contain a much larger body of behavioural checks, but they are only usable from
the Haskell test runner: the inputs are generated at runtime, and the expected
behaviour is expressed as a QuickCheck or Hedgehog `Property` or an `HUnit`
`Assertion`. CPS-0034 proposed exporting cases derived from those properties as
standalone UPLC programs, with expected results and budgets, in a form that any
implementation can consume.

The `generate-conformance-tests` executable implements that idea for a
representative subset of the existing properties. It deliberately reuses the
property generators rather than introducing a second, independent test language,
so that each property is defined once and inconsistencies cannot arise between
the test suite and the generated cases.

## 2. Summary of the CPS discussion

The CPS discussion shaped the design. The main points raised were:

* **Exchange format.** Both external reviewers preferred a file-based approach:
  generate programs and expected results into a client-specified directory,
  leaving comparison to the client. This avoids making the reference
  implementation part of the execution path. The reviewers also suggested (a) a
  JSON schema for metadata, with an optional description and (b) a minimal
  layout such as `<version>/<feature>/<test-id>.flat` alongside
  `<test-id>-exp.json`.

* **Determinism and size.** One reviewer asked for a deterministic seed, a
  configurable number of samples, and the ability to pre-generate a corpus
  rather than generate cases one at a time.

* **Structure and selection.** Both reviewers asked for a hierarchy and a way
  to run subsets. yHSJ preferred tagging cases with the version combinations
  they apply to; sierkov preferred a directory hierarchy of version → feature →
  test id, with separate datasets or generator configurations per version.

* **Diagnostics.** Our reply proposed a human-readable description of each case:
  the property being tested and the inputs, as a comment in `.uplc` files or a
  separate file accompanying binary `.flat` files. Both reviewers wanted
  enough metadata to make failures diagnosable without embedding the generator.

* **Contribution.** One reviewer argued that a Haskell-only generator raises the
  bar for outside contributions and suggested that the framework should be
  implemented in Rust instead. However, this prototype remains implemented in
  Haskell because it reuses the existing generators and the Plutus team's
  expertise; making contributions language-agnostic remains an open problem,
  with a DSL or translated/generated test descriptions as long-term
  possibilities.

* **Conformance targets.** Another reviewer argued for defining the conformance
  and coverage target first, evaluating implementations against a common
  dataset, and adding tests only when they objectively improve coverage or
  expose a disagreement. These issues are broader than those addressed by our
  prototype.

The prototype addresses the first two points above and part of the third: it
writes files into a client-specified directory, uses a recorded seed and a
configurable number of cases, has a hierarchical naming and filtering scheme,
and records run metadata in `info.json`. Version combinations, per-case
metadata, pre-generated corpora, coverage tracking and a contribution mechanism
are left for later (see §5).


## 3. Behaviour and interface

This section describes the command-line interface to the
`generate-conformance-tests` executable and the format of its output.  Output
files are stored in a hierarchy whose per-case layout matches the one used by
the original `plutus-conformance` test cases.  In addition, a file called
`info.json` is written to the root of the output directory: this contains information about
the arguments passed to the executable and should be sufficient to enable
re-generation of the outputs.

The prototype generates test cases from three of the existing sets of Haskell
property tests for sets of built-in functions in Plutus:

* Arithmetic and comparison functions operating on the `integer` type.
* Functions performing bitwise operations on the `bytestring` type.
* Functions operating on types in the `BLS12-381` elliptic curve pairing scheme.

More tests will be converted at a later date, and new ones may be added,
including ones involving the general behaviour of the Plutus language.

### 3.1 Command line interface

```
Usage: generate-conformance-tests [-o|--output-dir DIR] [-n|--num-files N]
                                  [-s|--seed INT] [--format flat|uplc|both]
                                  [-m|--match TEXT] [--list] [--clean]
                                  [--force] [--full-check]
```

| Option | Meaning |
| --- | --- |
| `-o`, `--output-dir DIR` | Root of the output tree. Default: `conformance-property-tests`. Must not exist or must be a directory. |
| `-n`, `--num-files N` | Numbered cases per property (terms, not sampled inputs). Default: 200. |
| `-s`, `--seed INT` | QuickCheck seed. If omitted, a seed is drawn and recorded in `info.json`. |
| `--format flat\|uplc\|both` | Output encoding. Default: `flat`. |
| `-m`, `--match TEXT` | Case-sensitive substring of `TYPE/MODULE/[GROUP/]PROPERTY`; repeatable, matches any. |
| `--list` | Print matching property paths without writing anything. |
| `--clean` | Remove existing cases of the selected properties; with no `--match`, remove every directory this tool owns. Other files are never removed. |
| `--force` | Write into a non-empty output directory. |
| `--full-check` | Typecheck each case before checking its property, as the normal tests do. Much slower. |

The tool refuses to write into a non-empty directory unless `--force` is given,
because files are only overwritten by name. `--clean` does not imply `--force`,
and a full `--clean` removes only the directories the tool writes (`integer/`,
`bitwise/`, `bls12_381/`) and `info.json`.

Exit status: 0 on success (and for `--help` and `--list`); 1 for any failure,
including a case that violates its property, a non-empty output directory
without `--force`, or a usage error.

A seed is always recorded (even when one is not supplied explicitly) so a run
can be repeated.

### 3.2 Naming scheme

A property is identified by a `PropertyId`, stored as a list of segments:

```
TYPE / MODULE / [GROUP /] PROPERTY
```

* **TYPE** is the family: `integer`, `bitwise` or `bls12_381`.
* **MODULE** is the Haskell module that defines the suite: `RingProperties`,
  `DivModProperties`, `CIP0122`, `BLS12_381`, and so on.
* **GROUP** is present for BLS: `G1`, `G2` or `pairing`.
* **PROPERTY** is a stable identifier derived from the property's function name
  (with any `prop_` prefix removed) or its key in the suite's list, for example
  `addition_associative`, `scalarMul_assoc`, `getSet`.

The segments are stored separately so that match keys always use `/` while file
paths use the platform separator. Duplicate identifiers within a suite are
rejected.

Case directories and files are named

```
<property>-<NNNNN>[-A|-B]
```

with the number padded to five digits. Each term is stored in its own directory
along with its expected result and budget.  The `-A` and `-B` suffixes are used
only for equality checks, where two terms are expected to evaluate to the same
result.  Rather than exporting a single program that compares the two results
(which is not always possible because not all UPLC built-in types have equality
operations), the generator exports them separately and leaves the comparison to
the client.  This also matches the file-based interface.  Equality is still
checked in Haskell when the files are generated, so the `-A` and `-B` versions
always have identical expected results, and a client may check that itself.

### 3.3 Output layout
Output files are stored in a hierarchy similar to the one indicated below.

```
DIR/info.json
DIR/integer/RingProperties/addition_associative/
    addition_associative-00001-A/
        addition_associative-00001-A.flat
        addition_associative-00001-A.flat.expected
        addition_associative-00001-A.budget.expected
    addition_associative-00001-B/
        ...
```

* `--format flat` writes `.flat` inputs; `--format uplc` writes `.uplc` inputs;
  `--format both` writes both.
* The evaluation golden file matches the input format: `<case>.flat.expected` or
  `<case>.uplc.expected`. It contains either the expected result as a program in
  the same encoding, or the marker `evaluation failure`.
* The budget file is always `<case>.budget.expected`; it contains either
  `({cpu: <n>\n| mem: <n>})` or `evaluation failure`. The format matches the
  existing conformance harness.
* Successful results are written as complete programs, stamped with UPLC
  version 1.0.0.

### 3.4 `info.json`

A successful run writes `info.json` at the root of the output directory. It is
removed at the start of a run and written last (via a temporary file), so
its presence means that the run completed successfully.

```json
{
  "schema": 1,
  "tool": { "name": "generate-conformance-tests", "version": "1.72.0.0" },
  "generatedAt": "2026-11-24T03:54:48Z",
  "options": {
    "format": "flat",
    "numFiles": 200,
    "seed": 1234567890,
    "match": [],
    "clean": false,
    "check": "fast"
  },
  "completeTree": true,
  "costModel": { "addInteger-cpu-arguments-intercept": 100788, "...": 0 },
  "totals": { "properties": 188, "numberedCases": 37600, "programs": 51800, "files": 155400 }
}
```

* `completeTree` is true only if the run was unfiltered, the directory was empty
  or cleaned beforehand, and nothing unrelated is in it, i.e. the directory
  contains exactly that run's cases.
* `costModel` is the full cost-model parameter map used for the budgets, so the
  run is identifiable even if the version does not change.
* There is deliberately no per-property breakdown or file list; the counts are
  aggregate.
* The file describes the run, not necessarily the whole directory: with
  `--force` and without `--clean`, cases from earlier runs may also be present.

### 3.5 Generated content and failure behaviour

Each written program is evaluated once with the reference implementation to
record its result and budget. Before a case is written, it is checked against
its property:

* **Default (`fast`)**: the terms are evaluated with the untyped Haskell CEK machine,
  the same evaluation used to record results. This confirms that the reference
  implementation satisfies the property, but does not typecheck the terms.
* **`--full-check`**: the check typechecks the terms and evaluates them with the
  Haskell typed evaluator used by the normal tests. A term that fails to typecheck stops
  generation.

A failure aborts generation at that case. The error names the property, the case
number, the property description and the reason (for example the two results of
a failed equality check), and the tool warns that the generated test cases are
incomplete. Files already written are left in place, no `info.json` is written,
and rerunning with the same destination directory requires `--force` or
`--clean` (or a manual cleanup).

### 3.6 Size and resource use

At the defaults (188 properties, `--num-files 200`, Flat only) the output is
about 51,800 programs in 155,400 files across about 52,000 directories. The
files contain about 30 MB of data but occupy roughly 620 MB on a typical
filesystem. On a fairly new laptop generation takes about 13 s on one core with
the default check and about 50 s with `--full-check`. Cases are written as they
are produced, so memory use does not grow with `--num-files` (about 35 MB peak
in testing).

## 4. Deliberate non-goals of the prototype

* Replacing the checked-in conformance suite, or running cases against
  alternative implementations from this tool.
* Covering every existing property: the bitwise test trees are still
  hand-written, and only a representative subset of the available families is
  exported.
* Version combinations, protocol versions and multiple Plutus versions. The
  generated programs are labelled 1.0.0 and use the default testing semantics
  and cost model; `info.json` records the cost model but not a version matrix.
* Per-case metadata or descriptions. The property name and description exist in
  the Haskell specs but are not yet written into the output files.
* Pre-generated public corpora or release artefacts.
* Parallel generation: suites and properties are generated sequentially.

## 5. Open questions and future work

1. **Version and semantics dimensions.** yHSJ asked for cases to be tagged with
   the version combinations they apply to; sierkov proposed a
   `<version>/<feature>/...` hierarchy. This needs a decision on whether the
   version is part of the path, a field in per-case metadata, or a generator
   configuration. The current layout has no version level.
2. **Per-case metadata.** A JSON sidecar (`<case>.json`) or a header comment in
   `.uplc` could carry the property description and the sampled inputs, as
   promised in the CPS discussion. This would also give clients a structured way
   to report failures, and would remove the reliance on property names.
3. **Profiles and coverage targets.** sierkov suggested a standard release
   profile (fixed seeds, sample counts, coverage expectations) and a smaller CI
   profile. A `--profile` option could encode these, and `info.json` could record
   which profile produced a corpus.
4. **Completeness of the test set.** The current `--num-files` is uniform, which
   over-samples cheap properties and under-samples expensive ones. Per-property
   counts, or a coverage-driven selection, would be more principled.
5. **Contributions.** Adding a property currently means editing Haskell.
   A simple description format, or a DSL for scripts and properties, would let
   others contribute cases without a Haskell toolchain. This is a substantial
   design problem, and any such format must still produce programs and expected
   results that the reference implementation can check.
6. **Pre-generated corpora.** Publishing a generated corpus (or a few profiles)
   would make onboarding easier and let implementations compare against a fixed
   dataset, at the cost of a release and storage process. The current output is
   explicitly regenerable and not committed.
7. **Diagnostics.** Relational properties are flattened into individual
   programs, so the relation itself (distinctness, for example) is not checked by
   a client running the corpus. Whether to preserve such relations in the case
   format, and how, is unresolved.
8. **Layout and naming.** The module names in the path (`RingProperties`,
   `CIP0122`) are Haskell-specific. A property-oriented hierarchy such as
   `integer/multiplyInteger/associativity` would be more portable, but requires
   an explicit naming scheme for every property.
9. **Parallel generation.** The suites are independent and could be generated in
   parallel; the prototype is sequential because the benefit was small relative
   to the complexity at this stage.

## 6. References

* CPS-0034 discussion: <https://github.com/cardano-foundation/CIPs/pull/1244>
* The tool's README: [`README.md`](README.md)
* Existing conformance suite: `plutus-conformance/README.md`
* Property suites and the `Check` type:
  `plutus-core/untyped-plutus-core/testlib/Evaluation/Builtins/`


------

## Appendix A: Implementation details

The remaining sections document some aspects of the internal architecture of the
tool.

### A.1 Pipeline
The basic structure of the tool is as follows:


```
PropertySpec lists (shared with the Tasty tests)
        │
        │  sample inputs with QuickCheck/Hedgehog
        ▼
      Check values ── validate with checkHolds/checkFailure
        │
        │  caseTerms
        ▼
 TermCase stream ── parse/validate ──▶ write programs, .expected and
        │                              .budget.expected files
        ▼
   per-property counts ──▶ info.json
```

The tool does not define any tests of its own. It samples the same generators
the property tests use, checks that the reference implementation satisfies each
sampled property, and records the reference implementation's result and budget
for the programs it writes.

### A.2 The `Check` type and adapting the property tests

#### A.2.1 Original structure

Each property suite had its own way of describing an unevaluated check:

* `Evaluation.Builtins.Integer.Conformance` had a `Check` type
  (`CheckEq`, `CheckTrue`, `CheckOk`, `CheckFails`, `CheckBoth`,
  `CheckImplies`) with a `Testable` instance.
* `Evaluation.Builtins.Bitwise.Conformance` had a different `Check`
  (`CheckSame`, `CheckConstant`, `CheckBoth`) and a Hedgehog interpreter.
* `Evaluation.Builtins.BLS12_381.Conformance` had `BlsCheck`
  (`EvaluatesTo`, `SameResult`, `CompressionBitSet`, `DistinctResults`,
  `Given`) with a `Testable` instance and BLS-specific export machinery.

A generator would therefore have had to understand three types and three
interpretations, and the three families had already started to diverge.

#### A.2.2 A single `Check`

The converted suites now share one type in `Evaluation.Builtins.Conformance`:

| Constructor | Meaning |
| --- | --- |
| `CheckEq PlcTerm PlcTerm` | Both terms evaluate successfully to equal results. |
| `CheckEvaluatesTo PlcTerm TypeErrorOrCekResult` | The term evaluates to a given result (including `CekError`). |
| `CheckTrue PlcTerm` | The term evaluates to `True`. |
| `CheckOk PlcTerm` | The term evaluates successfully (any value). |
| `CheckFails PlcTerm` | The term fails to evaluate. |
| `CheckBoth Check Check` | Both checks must hold. |
| `CheckImplies Bool Check` | The check applies only if the condition holds; otherwise the sample is discarded. |
| `CheckDistinct [PlcTerm]` | All terms evaluate successfully to pairwise distinct results. |
| `CheckSatisfies String PlcTerm (TypeErrorOrCekResult -> Bool)` | The result satisfies a labelled predicate (used for BLS compression bits). |

The type has a single QuickCheck `Testable` instance, used by the integer and
BLS properties, and a Hedgehog interpreter (`checkProperty`) in the bitwise
module. Both interpretations follow the same rules: a false precondition counts
as satisfied and no case is produced for it, and `CheckFails` requires an
evaluation failure rather than a type error (in the fast check, which does not
typecheck, a term that would fail to typecheck is reported as an evaluation
failure).

For generation, `checkHolds` evaluates a check exactly as the test instance
does and returns whether it holds; `checkFailure` returns a human-readable
reason instead, which is what makes the generator's error messages useful.
`guardCheck` combines the two: if the check does not hold, the terms are
replaced by a `ViolatedCase` carrying the reason. `caseTerms` extracts the terms
to export; `caseTermsUnchecked` is the same without validation, used where the
caller has already checked the whole check.

#### A.2.3 `PropertySpec`: one definition per property

Every property is now described by a record:

```haskell
data PropertySpec gen = PropertySpec
  { propertySpecId          :: String    -- stable identifier
  , propertySpecDescription :: TestName  -- human-readable name
  , propertySpecCheck       :: gen       -- sampler for inputs
  }
```

The integer suites write properties as functions with QuickCheck
arguments, for example `prop_addition_associative :: BigInteger -> BigInteger ->
BigInteger -> Check`. A small `GenerateCases` class (retained only for this
purpose) turns such a function into `Gen Check`, and `propertySpec` wraps it.
BLS and bitwise properties already produce `Gen Check` (QuickCheck and
Hedgehog respectively).

For the converted suites the list is used by both the Tasty tests
(`testPropertySpecs`, which applies the suite's QuickCheck limit) and the
generator (`generatePropertySpecs`); the bitwise tests are still built by hand
(see below). `checkUniqueIds` rejects duplicate identifiers in a suite, since
their cases would overwrite each other.

This removed the previous rank-2 `...PropertiesWith` callbacks from the integer
suites and the separate name lists in BLS. The bitwise Tasty tests are still
constructed by hand in `Definition.hs`; only their generator list has been
converted so far, and it carries `TODO`s to derive the tests from the specs.

### A.3 BLS: rewriting terms for export

Group elements cannot be encoded in Flat, so BLS cases cannot be exported
verbatim. Before writing, `portableTerm` replaces group constants with
expressions that reconstruct them from compressed bytes via `uncompress`, for
G1 and G2 and for lists of points. Group-valued results are compressed.
Budgets are measured after this transformation, since that is the program the
client will run. The property itself is checked on the original terms, before
rewriting, exactly as the normal tests do.

### A.4 Sampling

Inputs are sampled with a fixed generator size (30). Each property derives its
own random stream from the run seed and the property identifier (FNV-1a mixed
with a word drawn from the run seed). This has three consequences:

* different properties do not share the same random inputs;
* the cases for a property do not depend on which other properties are
  selected with `--match`;
* a run is reproducible from the seed, on a given revision.

The number of *terms* is what `--num-files` counts, not the number of sampled
inputs. An equality check (`CheckEq`) writes two terms under one case number
with `-A`/`-B` suffixes, whereas a check that combines several terms
(`CheckBoth`, `CheckDistinct`) contributes one numbered case per term. One
sampled input can therefore consume several numbers, and a small or odd
`--num-files` can write only part of a sample's terms.

### A.5 Verification

* `generated-conformance-cases-roundtrip` generates a small sample, in both
  textual and Flat formats and using both check modes, and runs it through the
  same discovery and golden comparison as the checked-in cases. It also checks
  that `info.json` totals match the files on disk and that `completeTree` is
  set correctly.

* `checkUniqueIds` rejects duplicate property identifiers before generation.

* The BLS suite has a test that every per-property limit refers to a property
  that still exists, so renaming a property cannot silently change its limit.

* As an external check, a small Rust program using `amaru-uplc` (not part of
  this repository) decodes and evaluates the generated Flat and textual cases
  and compares results and budgets. This was applied to a set of 1,036,000
  `.flat` test cases produced by `generate-conformance-tests -n 4000` and agreed
  exactly with the expected results, including the budgets.  The same set of
  test cases was accepted by the `haskell-conformance` test in the `plutus`
  repository.


