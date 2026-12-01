<h1 align="center">Constitution Script</h1>

The overall purpose of a "Constitution Script" is to define
in Plutus, that part of the *Cardano Constitution* which is possible to
be automated as a smart contract.

Currently, in this repository, we are focusing on defining a constitution
script to check that a `ParameterChange` proposal or `TreasuryWithdrawals` proposal
is "constitutional". In the future, we may
enhance the script to automate more parts of the *Cardano Constitution*.

The script is written in the high-level `PlutusTx` language, which
is subsequently compiled to `Untyped Plutus Core` and executed
on then chain upon every new Governance Proposal.

Being a smart contract, the constitution script is a validator function of the form:

``` haskell
const_script :: BuiltinData -> BuiltinUnit
```

The sole argument to this function is the `BuiltinData`-encoded `V3.ScriptContext`.
Note the absence of the 2 extra arguments, previously known as `Datum` argument and the `Redeemer` argument.
Since V3 and CIP-69, the `Datum` and `Redeemer` values are not passed anymore as separate function arguments,
but embedded inside the `V3.ScriptContext` argument.
The "proposal under investigation" is also embedded inside the `ScriptContext`.

`Datum` is not provided for the "constitution script", since it is not a spending validator.
`Redeemer` will be provided to the "constitution script", but the current script
implementations ignore any value given to it (see Clause D).

When the script is fully applied, one of the 2 cases can happen:

1. The script executes successfully by returning `BuiltinUnit`, which means that the Proposal under investigation is
*constitutional* (the next step of the process would be to vote on this proposal, but this is out-of-scope of this repository).

2. The script fails with an error. There can be many different reasons for a script error:

- logical error in the constitution script (in config and/or engine, see next section)
- Proposal is malformed
- Proposal violates a constitution rule.
- bug in the CEK evaluator

Irregardless of the specific error, the outcome is the same: the proposal would be *un-constitutional* (and no further steps will be taken for this proposal).

##  Constitution Rules (a.k.a. GuardRails)

The constitution rules (a.k.a. guardrails) may change in the future, which may require that the constitution script
be also accordingly updated, and re-submitted on the chain so as to be "enacted".

To minimise the chances of introducing bugs when the constititution script has to be updated,
we decided to separate the fixed "logic part" of the script from the
possibly evolving part, i.e. the "constitution rules".
For this reason, the constitution rules are separately given as a `PlutusTx` ADT
(with type `Config`), which when applied to the fixed-logic part (named `engine` for short)
yields the actual constitution script:

``` haskell
data Config = ... -- see Config/Types.hs
const_engine :: Config -> V3.ScriptContext -> BuiltinUnit
const_engine = ...fixed logic...

const_script :: V3.ScriptContext -> BuiltinUnit
const_script = const_engine my_config
```

In other words, the `Config` is "eliminated" statically at compile-time, by partially applying it to
the constitution engine.

These constitution rules can be thought of as predicates (PlutusTx functions that return `Bool`)
over the proposed values. We currently have 3 such predicates:

``` haskell
minValue configValue proposedValue = configValue Tx.=< proposedValue
maxValue configValue proposedValue = configValue Tx.>= proposedValue
notEqual configValue proposedValue = configValue Tx./= proposedValue
```

By default, every predicate listed for a parameter must hold. To accept a value that meets any one
of several alternatives instead, list the alternatives under `anyOf`, each as its own list of
predicates. A value is accepted if it meets every predicate of at least one alternative. For
example, this accepts zero, or any value from 300,000 through 600,000:

```json
{
  "type": "integer",
  "predicates": {
    "anyOf": [
      [{ "minValue": 0 }, { "maxValue": 0 }],
      [{ "minValue": 300000 }, { "maxValue": 600000 }]
    ]
  }
}
```

`anyOf` must list at least one alternative, and no alternative may be empty.

A parameter whose value is optional (a `Maybe`-like value, which a proposal may also set) is expressed in the `Config` by wrapping its rules with `ParamMaybe`.
In JSON, it is expressed `"optional": true`.
The predicates of such a parameter only apply when the proposal sets the value.
A proposal that unsets the value is always accepted.

An alternative & preferred method than constructing a `Config` inside Haskell, is to
edit a configuration file that contains the "constitution rules" laid out in JSON.
Its default location is at `data/defaultConstitution.json`,
with its expected JSON schema specified at `data/defaultConstitution.schema.json`.
After editing this JSON configuration file and re-compiling the cabal package, the JSON will be statically translated
to a `Config` PlutusTx-value and applied to the engine to yield a new script.
This is the preferred method because, first, it does not require any prior PlutusTx/Haskell knowledge
and second, there can be extra sanity checks applied: e.g. when parsing/translating the JSON to `Config`
or when using an external JSON schema validator.

## Dijkstra configuration

The default configuration follows the Dijkstra constitution draft v7, `constitution-draft-v7.md`.
Its Blake2b-256 anchor-data hash (CIP-0120), from `cardano-cli hash anchor-data --file-text`, is
`5360042a33c17f07ddf8f5f86ab6ddbc1c622433fa9e5468c18faea038b3e931`.
The parameter-update tags and list positions follow
[the Dijkstra ledger CDDL at 1d78754a70](https://github.com/IntersectMBO/cardano-ledger/blob/1d78754a701073420ab1b36a315d487cbdba9153/eras/dijkstra/impl/cddl/data/dijkstra.cddl#L685).
PARAM-01 limits updates to the parameters named in v7. Tag 38 accepts an unset pledge leverage.
`maxEndorserBlockReferencesSize` (tag 45) accepts 15,000 through 600,000 bytes, inclusive.
`maxEndorserBlockTxsSize` (tag 46) accepts zero or 90,112 through 12,000,000 bytes, inclusive.

The reference-script and quorum bounds below include both endpoints.

| Ledger tag | Draft v7 guardrails | Accepted range |
| --- | --- | --- |
| 33 | MFRS-08, MFRS-01a | 15–1,000 lovelace per byte |
| 34 | MRSB-04, MRSB-03 | 409,600–2,097,152 bytes |
| 35 | MRST-04, MRST-03 | 204,800–307,200 bytes |
| 36 | RSCS-04, RSCS-03 | 20,480–25,600 bytes |
| 37 | RSCM-02, RSCM-03 | 1.2–1.25 |
| 44 | LQST-03, LQST-04 | 68%–90% of total active stake |
| 48 | MRSEB-09, MRSEB-03 | 1,048,576–30,000,000 bytes |

## ChangedParameters Format

In case of a `ParameterChange` governance action, the ledger will construct out of the proposed parameters, a `ChangedParameters` value,
encode it as `BuiltinData`, then pass it onto us (the Constitution script) inside the `V3.ScriptContext`.
This `BuiltinData` object has the following format (in pseudocode):

```
ChangedParametersData = Map ChangedIdData ChangedManyValueData
ChangedIdData = I Integer
ChangedManyValueData =
     ChangedSingleValueData
   | List[ChangedSingleValueData...]
   -- ^ an arbitrary-length, heterogeneous (integer or ratio) list of values (to support sub-parameters)

ChangedSingleValueData =
     I Integer  -- a proposed integer value
   | List[I Integer, I Integer] -- a proposed numerator,denominator (ratio value)
   -- ^ a 2-exact element list; *BE CAREFUL* because this can be alternatively (ambiguously) interpreted
   -- as a many-value data (sub-parameter) of two integer single-value data.
   | Constr 0 [ChangedSingleValueData] -- set an optional value
   | Constr 1 []                       -- unset an optional value
   -- this is the encoding of Plinth's `Maybe`.
```

, where Map,I,List,Constr are the constructors of `PlutusCore.Data`
and `Integer` is the usual arbitrary-precision PlutusTx/Haskell `Integer`.
There is no other type of a changed parameter (e.g. nested-list parameter), so the script implementations will fail on any other format.

## Specification of script implementation

There can be many different implementations of the logic (engine) made for the constitution script.
A particular script implementation behaves correctly (is valid), when it
complies with **all** the following clauses:

### Clauses

- S01. If `thisGovAction` is `TreasuryWithdrawals _ _`, then `PASS` and no checks left.
- S02. If `thisGovAction` is `(ParameterChange _ proposedParams _)` and the decoded `proposedParams` is an empty list (a.k.a. Tx.AssocMap), then `UNSPECIFIED`.
- S03. If `thisGovAction` is `(ParameterChange _ proposedParams _)` and decoded `proposedParams` is a non-empty list,
start checking each proposed parameter in the list against the `Config`.
- S04. The Redeemer `BuiltinData` value is `UNSPECIFIED`.
- S05. In all other cases of decoded `ScriptContext` return `FAIL`.
- S06. Lookup in the `Config` the rules associated to the current `proposedParam`'s id and test these rules against the `proposedParam`'s value. If one or more tests fail => `FAIL`.
Otherwise, set the next `proposedParam` in the list as the current one and continue to (F).
- S07. If no `proposedParam` to check is left in the `proposedParams` list, `PASS` and no more checks left.
- S08. If a `proposedParam`'s id is not found in the `Config` => `FAIL`. This can happen if the parameter is unknown, or is known but wrongfully omitten from the config file.
- S09. If the `Config` says `{type: any}` under a given `proposedParam` , then do not try to decode the value of the `proposedParam`, but simply `PASS` and continue to next check.
- S10. In all other cases of `{type: integer/unit_interval/list}`, decode the `proposedParam` value according to the expected type (see "ChangedParameters Format"). If
the encoding of the `proposedParam` value does not match the expected encoding of that type, `FAIL`.
- S11. In case of expected type `list`, if more or less than the expected length of the list elements are proposed, `FAIL`.
- S12. If the `Config` says `{optional: true}` under a given `proposedParam` (i.e. `ParamMaybe`), then the `proposedParam` value must be encoded either as `Constr 1 []` (the parameter is being unset), in which case `PASS` without decoding or testing anything else for this `proposedParam`,
or as `Constr 0 [value]` (the parameter is being set), in which case continue checking `value` against the wrapped rules as per S09-S11.

### Legend

- `thisGovAction` : `(fromBuiltinData(v3_context) -> scriptcontextScriptInfo -> (ProposingScript _ (ProposalProcedure _ _ thisGovAction)))`
- `PASS`: An implementation accepts the check, and continues with the rest of the checks.
If there are no checks left, the script returns `BuiltinUnit`, thus deeming this proposal constitutional.
- `FAIL`: An implementation must make the overall script fail with an error (explicitly by calling `Tx.error ()` or implicitly e.g. `1/0`), thus deeming the proposal un-constitutional.
- `UNSPECIFIED`: The behavior is explicitly left unspecified, meaning that
implementations may decide to `PASS` or `FAIL` or loop indefinitely --- note that in reality, looping indefinitely
behaves the same as `FAIL` since plutus scripts are "guarded" by certain resource limits.

### Ledger guarantees

Although not part of the specification, the
ledger provides us extra **guarantees**, which a valid implementation may optionally
rely upon (i.e. take it as an assumption):

- G01. The underlying AssocMap does not contain duplicate-key entries.
- G02. The underlying AssocMap is sorted on the keys (the usual Ordering Integer).
- G03. The underlying AssocMap is not empty.
- G04. Unit_Interval's denominator is strictly positive.
- G05. Unit_Interval's numerator and denominator are co-prime.
- G06. Unit_Interval's value range is [0,1] (i.e. both sides inclusive).
- G07. Protocol parameter IDs are positive.
- G08. Redeemer is encoded as `()`.
FIXME: any governance proposal?

## Current script implementations

There are 2 engine implementations:

- `Unsorted`
- `Sorted`

`Unsorted` and `Sorted` must be valid implementations, so they must comply to all clauses [S01..].

`Unsorted` does not rely on any ledger guarantees.
`Sorted` as the name implies relies on sortedness to work and thus assumes the G01,G02 guarantees.
`Sorted` further requires that the `Config` is also sorted, which must be guaranteed **by-construction** when using the JSON `Config` format
(this is not currently guaranteed when manually constructing a `Config` ADT value).

Note that, although all implementations could theoretically work without problem with negative `proposedParam` ids,
the `Config` JSON format (not the ADT) and the Ledger are limited only to positive ids (see G07).

The **Sorted** implementation is the selected implementation to be used on the mainnet chain.

## Testing the implementations

The testing infrastructure generates artificial proposals and unit/random tests them
against the 2 valid implementations, unsorted and sorted.

The artificial proposals are built such as to satisfy all specification clauses `[S01..]` (required for validity).

Since this repository's testing infrastructure cannot be aware or test the ledger's behavior,
we have to make explicit the ledger guarantees  that the test code needs to rely upon.
To keep things simple and uniform, we decided that the (random) testing infrastructure has to rely on
the union (Sum) of the ledger guarantees required by all our current implementations, i.e. G01,G02.

### Config-driven property tests

Run these commands from the repository root. The optional `config-properties` suite runs **both
single-parameter and multi-parameter tests** by default. With Nix, enter the repository's GHC 9.6
shell and run the suite.

```sh
nix develop .#ghc96
cabal test cardano-constitution:test:config-properties -fconfig-properties --test-show-details=direct
```

For a local GHC 9.6 Cabal setup without R, select `cabal.project.constitution` explicitly.
The default `cabal.project` enables `inline-r`, which requires `libR`. If you already have
a constitution project file, use it. To create one in a fresh checkout, save the following as
`cabal.project.constitution` in the repository root.

```cabal
import: cabal.project

benchmarks: False

package plutus-core
  flags: -with-inline-r -with-cert
```

This local command runs the full property suite with a base of 500 samples, a 10× acceptance
multiplier, and replay seed 42.

```sh
cabal test cardano-constitution:test:config-properties \
  --project-file=cabal.project.constitution --enable-tests -fconfig-properties \
  --test-show-details=direct \
  --test-options='--quickcheck-tests=500 --accept-multiplier=10 --quickcheck-replay=42'
```

Omit `--quickcheck-replay` for fresh samples. To select tests or see generated values, replace
the `--test-options` argument in that command with one of the following.

| What to run | Argument |
| --- | --- |
| Single-parameter tests only | `--test-options='-p !/Multi-parameter/'` |
| Multi-parameter proposals only | `--test-options='-p Multi-parameter'` |
| One parameter by its JSON name | `--test-options='-p maxEndorserBlockTxsSize'` |
| Show the inputs for one parameter in a short, reproducible run | `--test-options='-p maxEndorserBlockTxsSize --quickcheck-verbose --quickcheck-tests=3 --accept-multiplier=1 --quickcheck-replay=42'` |

Filters also work alongside the full sampling and replay options. The package's ordinary
constitution test suite can be run separately with the same local project file.

```sh
cabal test cardano-constitution:test:cardano-constitution-test \
  --project-file=cabal.project.constitution --enable-tests --test-show-details=direct
```

#### Coverage and sampling

The suite reads `data/defaultConstitution.json` and tests every configured parameter and list
component against the compiled sorted validator on the Plutus CEK machine. It computes the
expected result independently from the JSON predicates using exact integer and rational arithmetic.
By default, each randomly sampled accepted interval gets 3,000 examples and each randomly sampled
rejected interval gets 300. The suite checks each exact boundary or excluded value directly. For a
finite integer interval it checks every value if there are at most 300, or if the accepted sample
budget covers the whole interval. The output labels these exhaustive checks with the number of
integers tested. For a list-valued parameter it varies one component at a time and keeps the others
valid. Separate cases cover optional values set and unset, zero and the gap below a positive range,
unrestricted cost-model values, and unlisted parameter tags. Unlisted tags are drawn mostly from the
gaps between configured tags and from just past the last one, since a uniform draw rarely reaches them.

The `Multi-parameter proposals` group tests changes submitted together in one governance action.
It checks every pair of configured parameters that have accepted values. For each pair it first
checks that both valid changes pass together, then replaces either or both with an out-of-range
value wherever one exists. Each such replacement must cause the entire proposal to fail.
The suite also generates larger sets of valid changes and inserts a single invalid change between
two valid tags to exercise the validator's traversal of the update.

Use `--quickcheck-tests` for the base sample count and `--accept-multiplier` for the positive
integer factor applied to acceptance-only properties (default 10). The multiplier also applies to
unrestricted cost models and proposals containing only valid changes. Mixed accept/reject
properties use the base count. Set the multiplier to 1 for equal random sample budgets. The total
proportion of accepted examples depends on how many accepted and rejected intervals the config defines.

For example, with a base of 500 and a multiplier of 10, `maxEndorserBlockTxsSize` gets
5,000 samples inside its accepted positive interval, 500 in each rejected interval, and individual
checks for zero and both endpoints. Increase the multiplier to 20 for 10,000 accepted samples.
The suite runs offline and can exercise numeric values that the ledger's parameter types would
reject before script evaluation.

Each verdict uses all predicates on the field together. A stricter bound can therefore mask a
redundant one. The fixed examples in the ordinary suite provide an independent check that the
configured numbers match the intended policy.

## Repository layout

- `src/Cardano/Constitution/Config/*` : types and instances for the `Config` ADT
- `src/Cardano/Constitution/Config.hs` : "predicate meanings" and umbrella module for the `Config`
- `src/Cardano/Constitution/Validator/Sorted.hs` : sorted engine
- `src/Cardano/Constitution/Validator/Unsorted.hs` : unsorted engine
- `src/Cardano/Constitution/Validator/Common.hs` : common code between the 2 engines
- `data/*` : contains the JSON configuration files
- `test/*`: testing code
- `app/create-json-envelope`: an executable to construct constitution script, ready to be submitted to the chain

## Building the script

The executable `create-json-envelope` compiles the guardrail script with the configuration in
`data/defaultConstitution.json`. It writes the script as a text envelope, ready to submit to the
chain. The package builds only with GHC 9.6. Run these commands from the repository root.

With Nix, enter the repository's GHC 9.6 shell first.

```sh
nix develop .#ghc96
cabal run cardano-constitution:exe:create-json-envelope -- guardrails.plutus
```

Without Nix, add `--project-file=cabal.project.constitution` to the `cabal run` command. That
project file is described in [Config-driven property tests](#config-driven-property-tests).

Then compute the script hash.

```sh
cardano-cli hash script --script-file guardrails.plutus
```

A New Constitution action sets this hash. Parameter-update and treasury-withdrawal proposals must
then reference it. Record the hash with the commit and the GHC version used, since the compiler is
the one input the commit does not pin.

Edits to `data/defaultConstitution.json` are picked up automatically, because the file is a
compile-time dependency. Edits that only change `$comment` fields leave the script and its hash
unchanged.
