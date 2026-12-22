# StructureCompetition (Lean 4.37.1 Formalization)

Monograph-grade Lean 4 formalization of `StructureCompetition/INTRINSIC.md` from `nuodeng33/open-math-lean-studies` (branch `research/mf25-function-field-abc`, commit `3ae3a2efe7c9eed3c29a8ddf8e83fa30abbb0704`).

## Toolchain & Dependencies

- Lean: `leanprover/lean4:v4.37.1` (see `lean-toolchain`)
- Mathlib: `v4.37.1` pinned at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` (see `lakefile.toml`)

## Module Layout

- `StructureCompetition/Basic.lean` — core definitions (`B_h, L, e_h, menuErr, W_j, W_∞, E_fixed, Γ`)
- `StructureCompetition/MenuError.lean` — 1-Lipschitzness, compact attainment, monotonicity, `W_j ↓ W_∞`, non-attainment & split examples
- `StructureCompetition/FiniteCover.lean` — finite-family attainment, `t`-neighborhood cover characterization, private targets, inclusion-maximal reduction
- `StructureCompetition/OpenLocus.lean` — `O_f`, `R_f`, and characterization of `R_f` as the largest open subset on which `f → L` is open
- `StructureCompetition/Components.lean` — connected components of `R_f` and **Theorem 1 (Maximal Strategies)**
- `StructureCompetition/Presentation.lean` — **Theorem 2 (Presentation Invariance)**, all three sufficient conditions (connected fibers, proper map, covering map), and the open-surjective counterexample
- `StructureCompetition/NormRobustness.lean` — **Theorem 3 (Norm-Robust Strict Advantage)**, smooth-norm boundary theorem, norm equivalence, and comparable norms
- `StructureCompetition/Perturbation.lean` — perturbation stability (`η + δ`, gap `2(η + δ)`), radius-2 truncation, and the cubic perturbation counterexample `f_a(t) = t^3 - a t`
- `Audit/Statements.lean` — type-signature ledger of all 39 main theorems
- `Audit/Axioms.lean` — `#print axioms` audit confirming only `[propext, Classical.choice, Quot.sound]`

## Monograph extensions

- [P2](Audit/STATUS_SYMMETRIC.md) covers the signed rank-one model, raw parameters, the line quotient, the stable core and norm-dependent errors. Its main lemmas are exported by StructureCompetition.
- [Matrix polynomial blocks](Audit/STATUS_BLOCKS.zh.md) extend P3 to products with the maximum operator metric.
- [MonographABC](../../Monograph/ABC/README.md) records the status of imported and new local lemmas. Ordered B parity remains open.
- [Full status and reproducibility](../../Monograph/FORMALIZATION_STATUS.md) distinguish the pinned input trees, independent reviews and unverified work.

## Reproducing verification

Use Lean 4.37.1 on PATH. In a clean checkout run the following from StructureCompetition/Lean.

```sh
lake exe cache get
python3 verify.py --replay --report /tmp/mf25-lean-audit.json
```

The script checks the version and manifest, builds the roots, runs each project source with `--trust=0`, checks the explicit axiom records, and compares the local module list to the kernel replay log. External dependency caches are reused.
