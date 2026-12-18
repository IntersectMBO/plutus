# Host decoding of Value in Data

## Single-pass native decoder

The two-pass baseline is the native decoder at `485e3c0343`. Both candidates checked
invariants while consuming CBOR. The first used the existing key and quantity instances
and an optional previous key. The second used specialized CBOR primitives and handled
the first key separately. The integrated version shares the specialized primitives with
the typeclass instances, builds singleton token maps directly and accumulates the other
maps in descending order. Each policy updates its caches when its last asset is read.

Mean elapsed ns per encoded byte, GHC 9.6.7, `-O1`, one pinned core. The mixed fixture
has 64 policies, 544 assets, two-byte keys and both unit amounts and negative bignums.
The native encoding adds a three-byte tag to the equivalent Data map.

| Policies × assets per policy | Legacy Data map | Two-pass native | First candidate | Second candidate | Integrated |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 × 64 | 10.9 | 37.7 | 11.0 | 11.3 | 10.2 |
| 64 × 1 | 12.3 | 41.6 | 10.9 | 9.8 | 10.0 |
| 1 × 4096 | 14.6 | 49.7 | 11.9 | 10.8 | 11.0 |
| 4096 × 1 | 27.2 | 76.1 | 11.3 | 11.7 | 11.2 |
| Mixed | 7.9 | 25.8 | 8.1 | 7.6 | 7.5 |

Allocated bytes per encoded byte on the same successful reads:

| Shape | Legacy Data map | Two-pass native | First candidate | Second candidate | Integrated |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 × 4096 | 174.0 | 314.1 | 110.1 | 112.1 | 96.1 |
| 4096 × 1 | 187.0 | 381.1 | 127.0 | 96.0 | 101.0 |
| Mixed | 109.3 | 191.4 | 74.4 | 71.5 | 65.6 |

Dropping the last byte from the mixed input reduced rejection time from 7.7 ns/byte
(two-pass) to 6.3 ns/byte (integrated). Allocations were 64.6 and 64.3 bytes/byte,
respectively. The integrated decoder also rejected both truncated 4096-entry shapes
faster than the two-pass baseline. In a separate process with the GC sampling settings
below, peak live bytes on a valid 4096-policy input fell from 1,023,552 to 734,008.

To reproduce the integrated mixed case inside the Nix shell:

```sh
cabal run bench:data-decode -- -L 0.15 --resamples 200 --regress allocated:iters -m prefix mixed +RTS -T
```

Use `scaling` in place of `mixed` for the size sweep. Divide the Criterion mean and
the allocation slope by the CBOR input length for each case. The results describe
one decode on the development host. They do not measure Ledger rereads or establish
a worst-case time bound for CBOR integer decoding.

## Two-pass baseline

The Criterion benchmark forces the encoded bytes before timing and forces the
decoded result. Each value contains 64 unit quantities and one-byte keys. Times
below are Criterion mean elapsed times in microseconds on the development host
with GHC 9.6.7.

| Policies × assets per policy | Map on base | Map with V enabled | Tagged V |
| --- | ---: | ---: | ---: |
| 1 × 64 | 2.76 | 3.02 | 10.56 |
| 64 × 1 | 6.11 | 6.44 | 22.77 |

The base run used benchmark commit `4dc965d452` on top of `59be1926a1`.
Run `cabal bench data-decode` in the Nix shell to compare both codecs.

For residency, build `bench:data-decode` and run the executable once per file
with `--decode-native FILE +RTS -T -A16k -G1`. Use `--decode-legacy` to select
the old decoder. The process reads the input before taking its baseline and
forces either the result or the rendered decoding error. The RTS samples live
bytes at garbage collections. All the processes below started with 11,584 live
bytes. Truncated inputs omit the last byte.

| Shape | Encoding | Input bytes | Allocated bytes | Peak live bytes | Truncated allocation | Truncated peak |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 1 × 64 | Map | 197 | 53,632 | 22,848 | 55,048 | 22,848 |
| 1 × 64 | V | 200 | 125,016 | 55,352 | 36,600 | 23,176 |
| 64 × 1 | Map | 386 | 104,032 | 29,680 | 105,448 | 29,680 |
| 64 × 1 | V | 389 | 237,912 | 62,768 | 66,840 | 29,176 |

These baseline measurements used the two-pass native decoder.

Charging for host decoding also depends on how often the ledger decodes stored
inline datums and how much work can be induced per paid transaction or block
byte. Those quantities require measurements at the ledger boundary.

## Scaling before the single-pass decoder

The `scaling` group uses two-byte big-endian keys and quantity 1 throughout.
Each row compares a nested Data map decoded by the legacy decoder with the
equivalent tagged Value decoded and validated by the V-enabled decoder. The
tag adds three bytes. The last two columns measure rejection after dropping
the final byte. Each column uses the actual input length as its denominator.

Criterion mean elapsed time in ns/byte on the same development host, GHC 9.6.7,
`-O1`, default RTS settings. Run the benchmark with
`-L 0.1 --resamples 100 -m prefix scaling` to repeat the size sweep.

| Policies × assets per policy | Map bytes | Map | V | Truncated Map | Truncated V |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 × 64 | 262 | 9.8 | 37.3 | 9.2 | 10.3 |
| 1 × 256 | 1,031 | 10.4 | 36.6 | 9.7 | 10.2 |
| 1 × 1024 | 4,103 | 11.9 | 41.5 | 9.8 | 10.7 |
| 1 × 4096 | 16,391 | 14.3 | 49.7 | 12.8 | 11.7 |
| 64 × 1 | 514 | 11.9 | 41.7 | 10.3 | 10.7 |
| 256 × 1 | 2,051 | 12.0 | 43.8 | 10.9 | 11.0 |
| 1024 × 1 | 8,195 | 14.0 | 48.7 | 11.9 | 11.4 |
| 4096 × 1 | 32,771 | 25.0 | 69.5 | 17.3 | 13.7 |

With the original two-pass decoder, valid V took 2.8–3.8 times as long per byte
as Map. With one asset per policy, V rose from 41.7 to 69.5 ns/byte across the
sweep. On truncated V, CBOR parsing failed before the map builder ran.

For a decoded collection of keys and quantities, `buildValueWith` scans each
policy and asset once. Ordering checks compare adjacent keys of at most 32
bytes. It constructs the maps with `fromDistinctDescList` and updates an
`IntMap` of size counts once per policy, with depth bounded by the machine
word width. This bounds the builder's work linearly in the number of entries
on a fixed machine. A bound for the complete wire decoder also needs to account
for reading CBOR keys and integers before their Value bounds are checked.
