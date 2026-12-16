# Coherence caps for tied ReLU reconstruction — Lean replay

This package contains the Lean sources for the statements in the version-three
preprint. Lean 4.24.0 and the exact Mathlib revision are pinned by
`lean-toolchain` and `lake-manifest.json`. The original input is
[version 2](https://doi.org/10.5281/zenodo.25114486); its supplementary scripts
remain available there. See SCOPE.md for the statement map and the limits of
this reproduction package.

With Elan and Git installed, unpack the ZIP, enter the included directory, and
run `sh replay.sh`. The first run fetches the pinned dependencies and standard
Mathlib cache. The script checks the ordered source hashes and compiles each
package source with `--trust=0` in a new output directory. Lake can also build
the package with `lake build`. The shell script prints the endpoint axiom
reports; the permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
An evaluated example is not used as a proof assumption.
