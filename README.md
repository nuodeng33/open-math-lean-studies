# Normalized logits and representation selection on finite multiplication tables

This Registry preparation adapts the [published O5 v2 Lean reproduction](https://doi.org/10.5281/zenodo.25305528) under CC BY 4.0, pinned and attributed to Minrui Xu. The original reproduction archive SHA-256 is `970c20ff4c3746e5f813099d1db866ad2de3aa5b91ffd72532875319563098b8`. See [the original proof-to-paper map](PROOF-INDEX.md) for the exact scope.

The [original MIT donor sources and license](donor/LICENSE) are retained under `donor/src/Transformer`, from Mikhail Borisov's [fixed donor commit](https://github.com/fxeqxmulfx/transformer/tree/81de463fb080dae67cde610dea100e35702f1f07). The upstream Apache-2.0 licenses for two incorporated subcomponents are preserved under [donor/third_party](donor/third_party); see also the original [source attribution](donor/UPSTREAM-SOURCES.txt). The separately added `donor/src/PinnedDonorCheck.lean` is first-party bridging code, not part of Borisov's work and not an axiom.

`O5Palomar` aggregates the solution, `Challenge` independently states the exact target declarations, with the actual irreducible character catalog rather than arbitrary supplied classes. The proof never imports the Challenge placeholders. The mathematical and analytic proof-scope distinctions in the published proof map remain in force.

```sh
lake build O5Palomar
lake env lean --trust=0 O5Palomar.lean
```

The official Comparator configuration is supplied separately from the source build.
