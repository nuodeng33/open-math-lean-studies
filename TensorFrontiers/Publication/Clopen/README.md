# OP-00127 · TR-10 compatibility package

**Minrui Xu** · [ORCID](https://orcid.org/0009-0004-9123-7093) · [Zenodo v1](https://doi.org/10.5281/zenodo.25659580) · [Problem](https://clopen.solutions/OP-00127/) · [Original proof and paper](https://github.com/nuodeng33/open-math-lean-studies/tree/5426d63df8a6c18c9a47e2b3f93296ef161102e6/TensorFrontiers)

## What is checked

The principal statement `TensorFrontiers.TR10.answer` refutes the assertion that the two least complex approximation budgets always coincide. The proof uses a concise cubic of dimension 9215. Both notions of approximation use entrywise convergence. The additional statements `Concrete.ranks` and `Stability.every_dimension` give the explicit rational witness and the family in every dimension at least 9215.

This package uses Lean 4.32.0 on Linux x86-64 and Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997`. The [original Lean 4.37.1 development](https://github.com/nuodeng33/open-math-lean-studies/tree/5426d63df8a6c18c9a47e2b3f93296ef161102e6/TensorFrontiers/Lean) remains the reference for the complete paper. The package contains the source dependencies of the listed statements, with a small root module that prints their axioms. The main statement file `Entrywise.lean` is byte-for-byte identical to its reference version.

To reduce peak memory, 1,920 individual `decide +kernel` proofs from nine files are distributed over 136 small modules. The names have module-visible scope so the importing proofs can refer to them. The statements and proof bodies agree line by line with the originals. Other changes adapt the names of matrix rank and conditional lemmas and the simplification of vector entries. The separate finite-dictionary corollary and its dependence on Xu and Wang’s monograph are documented in the original development.

## Files

- [TR10-OP-00127-TeX.tar.gz](TR10-OP-00127-TeX.tar.gz) contains a single self-contained `main.tex`. Its PDF has the same [rendered pages at 110 dpi](verification/render-check.txt) as the versioned preprint.
- [TR10-OP-00127-lean432-verified.tar.gz](TR10-OP-00127-lean432-verified.tar.gz) contains only the project sources, the Lake configuration, pinned toolchain and dependencies, and [preprint.toml](verification/preprint.toml).
- [SHA256SUMS](SHA256SUMS) covers both archives. The [source file inventory](verification/tr10-4.32.0.sha256) covers every file inside the Lean archive.

## Local verification

A [separate Lake build](verification/lake.txt) used `lake --no-cache --no-ansi --wfail build TensorFrontiers`. The [source check](verification/build.txt) covers 277 project modules compiled with `--trust=0`. The [audit](verification/audit10.txt) covers 8779 declarations including 7873 theorem constants, three named axiom reports and 35 required dependency paths. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The [module replay](verification/tr10-refs.txt) and the [replay from an empty kernel environment](verification/tr10-fresh.txt) both exited successfully.

Run the file and record comparison with Python 3.11 or newer. For an independent kernel check, run the remaining commands in a clean directory with Lean managed by elan. A low thread count reduces peak memory.

```sh
python3 -B check_bundle.py
mkdir proof
tar -xzf TR10-OP-00127-lean432-verified.tar.gz -C proof
cp verification/Audit10.lean proof/Audit.lean
cd proof
export LEAN_NUM_THREADS=1
lake exe cache get
lake build TensorFrontiers
lake env lean --trust=0 -j1 -DwarningAsError=true Audit.lean
lake env leanchecker -v TensorFrontiers
lake env leanchecker -v --fresh TensorFrontiers
```

The results above are local checks. Platform verification and statement review have their own status. OpenAI models assisted with proof development, writing, source checks and the compatibility port. No human peer review is implied.
