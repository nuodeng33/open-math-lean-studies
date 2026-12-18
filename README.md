# Noncancelling mixed-frequency minimizers for modular addition — Lean 4 verification

This is a Lean 4.37.0-rc1 port of the [December 16 Lean reproduction](https://github.com/nuodeng33/open-math-lean-studies/tree/cce3b3ba842638f9897d23d9a833f3f9f29fc775/NeuralNetworkResearch/release/lean-2026-12-16/mais-o6) of Minrui Xu's O6 manuscript, under CC BY 4.0. Its published Lean ZIP has SHA256 `1a1a6aabf48af0b55e69727f215c1ac09e6e2bab2a083703c32cde5013bf8add`; the bytes in the linked GitHub revision were checked against that digest. The v1 mathematical manuscript is [Zenodo 25079732](https://doi.org/10.5281/zenodo.25079732). The newer [v2 record](https://doi.org/10.5281/zenodo.25295524) advertises a Lean reproduction. The SHA256 above identifies the pinned upstream Lean ZIP, not the v1 manuscript archive or this port.

[UPSTREAM-REPLAY.md](UPSTREAM-REPLAY.md) preserves the historical v1 crosswalk to the eight verified endpoints. The solution entrypoint is `MAISO6Paper`; the separate specifications are in `Challenge`, which Solution does not import. At the original fixed width, the proof constructs noncancelling exact fits and a full-rank derivative for odd p ≥ 5 and H ≥ p². At H ≥ p³ it establishes the stated local volume law and comparison with all exact fits; the exact ordered Gram statements remain part of the check. No p=5, H=9 claim is made. The port uses module declarations and explicit names for proof-irrelevant index bounds.

Use the committed Lean toolchain and dependency lock. From this directory:

```sh
lake build MAISO6Paper
lake env lean --trust=0 MAISO6Paper.lean
```

The exact Palomar comparison uses `comparator.o6.json`. The clean source build, Comparator, and editorial review are distinct checks.
