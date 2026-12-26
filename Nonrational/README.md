# Thirteen vertices suffice for a nonrational four-polytope

[Minrui Xu](https://orcid.org/0009-0004-9123-7093) · Lean 4.37.1 · Preprint v1

[PDF](Paper/thirteen.pdf) · [LaTeX](Paper/thirteen.tex) · [DOI 10.5281/zenodo.25666451](https://doi.org/10.5281/zenodo.25666451) · [Lean and source ZIP](https://zenodo.org/records/25666451/files/Nonrational-source-v1.zip?download=1) · [Public record](Publication/README.md) · [Upstream issue](https://github.com/google-deepmind/formal-conjectures/issues/12316)

There is a four-polytope with thirteen vertices whose nonempty face poset has no rational realization. For every subfield \(K\subseteq\mathbb R\), the constructed type is realizable over \(K\) exactly when \(\sqrt5\in K\). A second example has fourteen vertices and the same field criterion.

This answers the [upper-bound question](https://github.com/google-deepmind/formal-conjectures/blob/685248b9d6c7d694d8f07fa39723ebd7d4c32768/FormalConjectures/Arxiv/1803.05205/NonrationalFourPolytopes.lean#L70-L74). One may take \(13\) for the requested \(n\le14\). Combined with [Folkerts' lower bound](https://doi.org/10.5281/zenodo.24366475), this leaves 11, 12 and 13 as possible minima. The lower bound is prior work. This project does not decide between those values.

## Proof map

| Result | Source |
| --- | --- |
| Exact upper variant and field of realization at 13 | [ThirteenSolution](Lean/Fourteen/ThirteenSolution.lean) |
| Existence and field of realization at 14 | [Solution](Lean/Fourteen/Solution.lean), [Field](Lean/Fourteen/Field.lean) |
| Exact real models over the golden field | [ThirteenReal](Lean/Fourteen/ThirteenReal.lean), [Real](Lean/Fourteen/Real.lean) |
| Transfer through the actual exposed face poset | [TransferShared](Lean/Fourteen/TransferShared.lean), [TransferOrder](Lean/Fourteen/TransferOrder.lean) |
| Seven constraints, including the reused auxiliary label | [ThirteenRidges](Lean/Fourteen/ThirteenRidges.lean), [Ridges](Lean/Fourteen/Ridges.lean) |
| Forced ratio and descent to the field of the points | [Rigidity](Lean/Fourteen/Rigidity.lean), [Rational](Lean/Fourteen/Rational.lean) |
| Ordinary minimum rank 5 or 6 for the positive support pattern | [RankInstances](Lean/Fourteen/RankInstances.lean) |
| Rational factors with just one exceptional entry | [ThirteenLimit](Lean/Fourteen/ThirteenLimit.lean), [Limit](Lean/Fourteen/Limit.lean) |
| Field-dependent error for one versus two labelled configurations | [MenuInstances](Lean/Fourteen/MenuInstances.lean) |

## What changes when the labels can change?

Each strategy fixes a list of points with coordinates in \(K\). A test is answered by choosing a real affine functional nonnegative on the list and reading which entries are positive. The targets are the binary positive support rows of the displayed models, with the sup metric. Chapter 7 of Xu and Wang, [*Structural Competition in Computation*](https://doi.org/10.5281/zenodo.25578336), gives the common error framework.

For either size, if \(\sqrt5\notin K\) the fixed error is one, while two labellings of a single rational vertex set have zero menu error. If \(\sqrt5\in K\), one configuration suffices. The advantage concerns binary supports. With actual slack values, a rational entry can approach zero from above. The geometric nonrealizability proof does not assume the menu result.

## Verification

Keep the sibling directory `StructureCompetition/Lean`. Starting here with Lean 4.37.1 installed, run

```sh
python3 -B Certificate/tables.py
python3 -B Verification/compare_target.py
cd Lean
lake exe cache get
lake build Fourteen
lake env lean --trust=0 -j1 -DwarningAsError=true Audit.lean
python3 -B verify.py --fresh
```

The optional `--upstream /path/to/formal-conjectures` checks the complete frozen upstream file by SHA-256. `verify.py --packages /path/to/.lake/packages --fresh` accepts an existing directory of pinned dependencies. The [Lean verification](Verification/verify.log) covers all 47 project modules with only the standard three axioms permitted. The separate [source review](Verification/scope.md) describes the precise scope. The standard-library Python [cross-check](Verification/certificates.txt) enumerates supporting hyperplanes, checks all 553 signs and compares arithmetic and polynomial data with the Lean tables. It is supplementary to the proof.

The geometric definitions and upper question originate in Formal Conjectures under the [Apache License 2.0](LICENSE-FormalConjectures). The local formulation omits the database annotations, uses Mathlib directly and supplies its own proofs. The project builds on [Folkerts' fifteen-vertex result](https://doi.org/10.5281/zenodo.25210808).

OpenAI models assisted with the search, proof design, formalization and review. No external peer review is claimed.
