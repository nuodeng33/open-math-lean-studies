# The extension complexity of polygons is of square-root order in the worst case

[Minrui Xu](https://orcid.org/0009-0004-9123-7093) · Lean 4.37.1 · Preprint v1

[PDF](Paper/polygons.pdf) · [LaTeX](Paper/polygons.tex) · [DOI 10.5281/zenodo.25666351](https://doi.org/10.5281/zenodo.25666351) · [Lean and source ZIP](https://zenodo.org/records/25666351/files/PolygonXC-source-v1.zip?download=1) · [Public record](Publication/README.md) · [Upstream issue](https://github.com/google-deepmind/formal-conjectures/issues/12315)

Every nonempty list of \(n\) points in the plane has a convex hull with a bounded linear extension of size at most \(168\sqrt n+6\). This proves the planar case of the conjecture following Theorem 1.3 of Kwan, Sauermann and Zhao, [*Extension complexity of low-dimensional polytopes*](https://doi.org/10.1090/tran/8614). The extension projects exactly onto the hull. The size counts inequalities, with equations free.

| Result | Lean entry |
| --- | --- |
| The original conjecture with \(C=174\) and the stronger list bound | [Solution](Lean/PolygonXC/Solution.lean) |
| \(\sqrt{8n}-3\le\mathrm{pc}(n)\le168\sqrt n+6\) for every \(n\ge3\) | [Worst](Lean/PolygonXC/Worst.lean) |
| Width \(84\sqrt n\) for all lower tests of a strict chain | [Chain](Lean/PolygonXC/Chain.lean) |
| Common scaling, including constraints from long cycles | [CycleScale](Lean/PolygonXC/CycleScale.lean) |
| Dictionaries for matrices of ordinary rank at most three | [Competition](Lean/PolygonXC/Competition.lean) |
| Necessary inequality \(8m\le j(r+3)^2\) for universal exact menus | [LowerMenu](Lean/PolygonXC/LowerMenu.lean) |
| Finite attainment on the tangent curve | [Threshold](Lean/PolygonXC/Threshold.lean) |

The worst-case order concerns planar polygons. Neither an optimal constant nor a bound in every fixed dimension is claimed. The self-contained lower bound is weaker than [Padrol's Corollary 20](https://doi.org/10.1137/16M1063721).

## Two proof paths

For the polygon theorem, start with [the lift](Lean/PolygonXC/GlobalLift.lean), then follow [the reduction to chains](Lean/PolygonXC/Global.lean) and [the block argument](Lean/PolygonXC/Chain.lean). The same generators represent **all** nonnegative affine tests on the given rows. Only their coefficients depend on the test. The fixed generators give a single bounded polyhedron and linear projection.

The second path applies Chapter 7 of Xu and Wang, [*Structural Competition in Computation*](https://doi.org/10.5281/zenodo.25578336), to nonnegative dictionaries. For \(m\) columns, positive menu budget \(j\) and width \(r\), each column may use one dictionary from a common menu. Universality ranges over all positive row counts and matrices in the unit cube of rank at most three. If \(m\le jk\), then \(r\ge168\sqrt k+5\) suffices. The necessary bound above has the same order for \(1\le j\le m\). For a compact curve of tangent columns with \(n\ge2\) rows, the exact threshold for zero error at a finite budget is \(r\ge\min(n,3)\). At smaller positive widths every finite budget has positive error, tending to zero as the budget grows. The proof of convergence uses the book's finite approximation theorem. The independent polygon argument does not require that theorem.

## Reproduce the checks

Retain the sibling directory `StructureCompetition/Lean`. With the toolchain installed, start at this directory.

```sh
cd Lean
lake exe cache get
lake build PolygonXC
lake env lean --trust=0 -j1 -DwarningAsError=true Audit.lean
python3 -B verify.py --fresh
python3 -B ../Verification/compare_target.py
python3 -B ../Verification/examples.py
```

An existing pinned dependency directory may be supplied to `verify.py` with `--packages /path/to/.lake/packages`. Use `--upstream /path/to/formal-conjectures` with `compare_target.py` to check the two upstream files by SHA-256 as well. The default compares the local declarations with frozen excerpts.

The [verification record](Verification/verify.log) covers 64 project modules, including the two imported book modules. The checker recompiles into an empty directory, audits every project declaration, checks required proof dependencies, replays the local modules and then runs `leanchecker --fresh`. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. This is a kernel check under the pinned toolchain. The [initial scope audit](Verification/scope.md) covers the first 61 modules. A [second reading](Verification/paper-review.md) also covers the finite-attainment result. These are AI-assisted reviews. The [finite examples](Verification/examples.py) are supplementary.

The polygon predicates, formulation definitions and question come from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/685248b9d6c7d694d8f07fa39723ebd7d4c32768) under the [Apache License 2.0](LICENSE-FormalConjectures). The local files import Mathlib directly and omit database annotations.

OpenAI models assisted with the mathematical development, formalization and source review. No external peer review is claimed.
