# Host decoding of Value in Data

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

Charging for host decoding also depends on how often the ledger decodes stored
inline datums and how much work can be induced per paid transaction or block
byte. Those quantities require measurements at the ledger boundary.
