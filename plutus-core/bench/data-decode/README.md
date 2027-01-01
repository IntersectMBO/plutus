# Host decoding of Value in Data

`bench:data-decode` decodes each fixture three ways: a nested Data map with the
legacy decoder (`legacy-map`), the same map with the V-enabled decoder (`map`) and
the equivalent tagged Value with the V-enabled decoder (`value`). The first pair shows
what accepting V adds to decoding ordinary Data. The second pair shows what the native
encoding adds over the same entries encoded as a Data map. Each case times a valid
input (`success`) and the same input without its last byte (`truncated`). The encoded
bytes are forced before timing and the decoded result is forced.

The `one-policy` and `many-policies` fixtures hold 64 unit quantities under one-byte
keys. The `scaling` group uses two-byte big-endian keys and quantity 1 in 1 × n and
n × 1 shapes for n from 64 to 4096. The `mixed` fixture has 64 policies, 544 assets,
two-byte keys and both unit amounts and negative bignums. The native encoding adds a
three-byte tag to the equivalent Data map.

## Decoder cost

`decodeValue` checks keys and quantities as it reads them, builds singleton token
maps directly and updates the cached counts when it finishes each policy. It visits
each policy and asset once and compares adjacent keys of at most 32 bytes. Because it
checks the order as keys arrive, it builds each map in linear time without sorting.
It updates the size-count `IntMap` once per policy, with depth bounded by the machine
word width. This bounds the work of checking entries and building maps on a fixed
machine. A bound for the complete wire decoder also needs to account for reading CBOR
keys and integers before their Value bounds are checked.

## Running

To time the mixed case on one core inside the Nix shell:

```sh
taskset -c 0 cabal run bench:data-decode -- -L 0.15 --resamples 200 --regress allocated:iters -m prefix mixed +RTS -T
```

Use `scaling` in place of `mixed` for the size sweep. Divide the Criterion mean and
the allocation slope by the CBOR input length of each case to compare shapes.

For residency, build `bench:data-decode` and run the executable once per file with
`--decode-native FILE +RTS -T -A16k -G1`, where `FILE` holds a CBOR-encoded Data
value. Use `--decode-legacy` to select the legacy decoder. The process reads and
forces the input before taking its baseline, then forces either the result or the
rendered decoding error. The RTS samples live bytes at garbage collections.

The benchmark measures one decode on one host. Charging for host decoding also
depends on how often the ledger decodes stored inline datums and how much decoding
work a paid transaction or block byte can induce. Those quantities require
measurements at the ledger boundary.
