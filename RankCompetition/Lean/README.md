# RankCompetition

Use Lean 4.37.1 and the repository's pinned Mathlib checkout. The package depends on the sibling `StructureCompetition/Lean` project at its original path. The first build needs network access for dependencies unless all sources and caches are available locally.

```sh
cd RankCompetition/Lean
python3 prepare.py
lake exe cache get
LEAN_NUM_THREADS=1 python3 verify.py
```

`prepare.py --source /path/to/lean-statements` accepts an offline checkout of the original [OpenProblemsInNLA repository](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/948b4acd40fdc5ff849adb5a64266d2e43eb4f77/lean-statements). The verifier also accepts that option. Generated sources live in `deps/`. Each source and prepared file has a SHA-256 checksum in `tr06.lock.json`. The small compatibility edits refer to zero-based line intervals, with the stop index excluded. They operate on the pinned input after replacing the external LeanCert import, option and diagnostic commands by blank lines. Changes concern proof elaboration, import selection, updated theorem names and interfaces, typeclass resolution and tactic budgets. The mathematical definitions in the upstream statement are unchanged. The dependency includes pre-existing deprecation and module-format warnings.

The imported TR-06 development is the work of its original contributors, credited in the source headers. See the [original proof](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/948b4acd40fdc5ff849adb5a64266d2e43eb4f77/lean-statements/NLA/Proofs/TR06) and [problem provenance](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/948b4acd40fdc5ff849adb5a64266d2e43eb4f77/tensor-computations/TR-06). In particular its angular mean theorem and chart infrastructure are prior work. This package uses the underlying CP model, derives the ordinary numerator and proves divergence by a separate argument.

## Reading the checks

- `lake build NLA RankCompetition` builds the external tensor library and the local development. The build passes `--trust=0` to Lean.
- `Audit.lean` checks the axiom closure of every declaration in the project, including private declarations. The whitelist is `propext`, `Classical.choice` and `Quot.sound`. Named public statements also have explicit `#print axioms` reports.
- Proof dependency checks traverse declaration bodies. An import, a comment or a citation is insufficient for these checks.
- `verify.py` compares audited modules with the source inventory and invokes `leanchecker` for kernel replay. For a development pass, `--no-replay` runs just the build and audit.
- The external enumeration in `../NR01/exact` does not enter the Lean proof environment. No generated search verdict is assumed as an axiom.
