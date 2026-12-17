# Noncancelling mixed-frequency minimizers for modular addition — Lean 4 verification

This is a Registry packaging adaptation of Minrui Xu's [published O6 v2
formalization](https://doi.org/10.5281/zenodo.25295524), distributed under
CC BY 4.0. The original archive SHA256 is
`1a1a6aabf48af0b55e69727f215c1ac09e6e2bab2a083703c32cde5013bf8add`.
[UPSTREAM-REPLAY.md](UPSTREAM-REPLAY.md) identifies the numbered statements
and records the proof-to-paper crosswalk.

The solution entrypoint is `MAISO6Paper`; the separate independently
stated specifications are in `Challenge`. The Solution never imports
Challenge; its eight statements are audited with `#print axioms`.
The original source was adapted to the declared Lean/Mathlib pins, using
explicit names for the proof-irrelevant bounds on the two Gram eigenvalue
indices. Neither the numerical assumptions nor the scope of the statements
were strengthened or weakened.

```sh
lake build MAISO6Paper
lake env lean --trust=0 MAISO6Paper.lean
```

For exact independent package verification use the Palomar Comparator
configuration supplied here; a local build is not itself a registry decision.
