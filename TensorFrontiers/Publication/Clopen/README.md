# OP-00131 · TR-19 compatibility package

**Minrui Xu** · [ORCID](https://orcid.org/0009-0004-9123-7093) · [Zenodo v1](https://doi.org/10.5281/zenodo.25659620) · [Problem](https://clopen.solutions/OP-00131/) · [Original proof and paper](https://github.com/nuodeng33/open-math-lean-studies/tree/5a64c8609e4ea1d3e6c877152539b670daa7e941/TensorFrontiers)

## What is checked

The principal statement `TensorFrontiers.TR19.answer` identifies the ratio by a finite calculation on the dimensions, proves both optimization statements and supplies a tensor attaining equality. The additional statements `entrywise` and `solve_correct` check the coordinate form and the isolating data. The general calculation has very large worst-case bounds. The four outstanding numerical evaluations in the small table were not run.

This package uses Lean 4.32.0 on Linux x86-64 and Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997`. The [original Lean 4.37.1 development](https://github.com/nuodeng33/open-math-lean-studies/tree/5a64c8609e4ea1d3e6c877152539b670daa7e941/TensorFrontiers/Lean) remains the reference for the complete paper. The package contains the source dependencies of the listed statements, with a small root module that prints their axioms. The main statement file `Answer.lean` is byte-for-byte identical to its reference version.

The port adjusts older theorem names, tactic imports, order instance selection and finite-dimensional continuity proofs. Two compatibility definitions supply the continuous tensor product map and real closedness of the reals. The proof audit follows the calls to `StructureCompetition.RealProjection.Control.lift` and `StructureCompetition.BinaryMode.exceptional_slices`. The separate finite-dictionary result of Section 12 is checked in the original development.

## Files

- [TR19-OP-00131-TeX.tar.gz](TR19-OP-00131-TeX.tar.gz) contains a single self-contained `main.tex`. Its PDF has the same [rendered pages at 110 dpi](verification/render-check.txt) as the versioned preprint.
- [TR19-OP-00131-lean432-verified.tar.gz](TR19-OP-00131-lean432-verified.tar.gz) contains only the project sources, the Lake configuration, pinned toolchain and dependencies, and [preprint.toml](verification/preprint.toml).
- [SHA256SUMS](SHA256SUMS) covers both archives. The [source file inventory](verification/tr19-4.32.0.sha256) covers every file inside the Lean archive.

## Local verification

A [separate Lake build](verification/lake.txt) used `lake --no-cache --no-ansi --wfail build TensorFrontiers`. The [source check](verification/build.txt) covers 240 project modules compiled with `--trust=0`. The [audit](verification/audit19.txt) covers 3844 declarations including 2902 theorem constants, three named axiom reports and 51 required dependency paths. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The [module replay](verification/tr19-refs.txt) and the [replay from an empty kernel environment](verification/tr19-fresh.txt) both exited successfully.

Run the file and record comparison with Python 3.11 or newer. For an independent kernel check, run the remaining commands in a clean directory with Lean managed by elan. A low thread count reduces peak memory.

```sh
python3 -B check_bundle.py
mkdir proof
tar -xzf TR19-OP-00131-lean432-verified.tar.gz -C proof
cp verification/Audit19.lean proof/Audit.lean
cd proof
export LEAN_NUM_THREADS=1
lake exe cache get
lake build TensorFrontiers
lake env lean --trust=0 -j1 -DwarningAsError=true Audit.lean
lake env leanchecker -v TensorFrontiers StructureCompetition
lake env leanchecker -v --fresh TensorFrontiers
```

The results above are local checks. Platform verification and statement review have their own status. OpenAI models assisted with proof development, writing, source checks and the compatibility port. No human peer review is implied.
