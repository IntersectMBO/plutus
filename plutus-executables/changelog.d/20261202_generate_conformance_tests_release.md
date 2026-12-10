### Added

- Releases now ship prebuilt [`generate-conformance-tests`](https://github.com/IntersectMBO/plutus/tree/master/plutus-executables/executables/generate-conformance-tests) executables for Linux x86_64 and macOS Apple Silicon, alongside `uplc`, `plc`, `pir` and `plutus`. Like the others they are self-contained: the cryptography libraries (libsodium, libblst, libsecp256k1) are linked in, so nothing needs to be installed to run them.
