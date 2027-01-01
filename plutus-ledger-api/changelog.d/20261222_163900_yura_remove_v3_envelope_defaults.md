### Removed

- Removed `writeCodeEnvelope` and `compiledCodeEnvelope` from `PlutusLedgerApi.Envelope`.
  Pass the ledger language explicitly to `writeCodeEnvelopeForVersion` or
  `compiledCodeEnvelopeForVersion`, respectively.
