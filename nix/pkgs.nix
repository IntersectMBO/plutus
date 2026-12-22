{ inputs, system }:

# Provides `pkgs` with project overlays and workarounds.
import inputs.nixpkgs {
  inherit system;
  config = inputs.haskell-nix.config // {
    # plutus-cert declares no license, which haskell.nix maps to a license that
    # nixpkgs treats as unfree, so nixpkgs refuses to evaluate it. Allow just
    # that package rather than all unfree packages.
    allowUnfreePredicate = pkg:
      let name = inputs.nixpkgs.lib.getName pkg;
      in name == "plutus-cert" || inputs.nixpkgs.lib.hasPrefix "plutus-cert-" name;
  };
  overlays = [
    inputs.iohk-nix.overlays.crypto
    inputs.iohk-nix.overlays.cardano-lib
    # haskell.nix's overlay, with a patched iserv-proxy. On Windows, Template
    # Haskell runs in iserv-proxy-interpreter under wine, whose runtime linker
    # only finds CRT functions that are in iserv-proxy's symbol table. Win32's
    # ellipse.c calls sin and cos, which GCC merges into `sincos`, which is
    # missing from that table, so loading Win32 fails with "unknown symbol
    # `sincos'". Remove this once haskell.nix's iserv-proxy lists sincos.
    (import "${inputs.haskell-nix}/overlays" {
      sources = inputs.haskell-nix.inputs // {
        self = inputs.haskell-nix;
        iserv-proxy = inputs.nixpkgs.legacyPackages.${system}.applyPatches {
          name = "iserv-proxy-src";
          src = inputs.haskell-nix.inputs.iserv-proxy;
          patches = [ ./patches/iserv-proxy-windows-sincos.patch ];
        };
      };
    }).combined
    inputs.iohk-nix.overlays.haskell-nix-crypto
    inputs.iohk-nix.overlays.haskell-nix-extra

    # Disable the libsigsegv test suite on x86_64-darwin.
    #
    # On Apple Silicon machines using older Rosetta releases,
    # libsigsegv's stack overflow tests fail with "Abort trap"
    # due to incomplete emulation of synchronous exceptions.
    #
    # Newer Rosetta versions (e.g. darwin24.6.0) do not exhibit this issue,
    # so this workaround can be removed once those versions are widespread.
    #
    # This package is a transitive dependency of TeX Live,
    # so without this overlay TeX Live cannot be built with affected
    # Rosetta versions.
    #
    # TODO: Remove this once `ci.iog.io` macOS builders are updated to a
    # newer version of macOS.
    (final: prev: {
      libsigsegv = prev.libsigsegv.overrideAttrs (old: {
        doCheck = old.doCheck && prev.stdenv.hostPlatform.system != "x86_64-darwin";
      });
    })
  ];
}
