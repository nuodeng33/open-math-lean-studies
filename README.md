# O3: Identifiability and sample complexity of nonnegative dictionary learning

This is a preflight candidate for Minrui Xu's formalization. The original mathematical exposition is [v1, 10.5281/zenodo.25079690](https://doi.org/10.5281/zenodo.25079690). The deposited [v2, 10.5281/zenodo.25295554](https://zenodo.org/records/25295554) preserves that exposition and supplies the original end-to-end Lean 4.24 reproduction ZIP. That exact ZIP has Zenodo MD5 `cf3291c9b00241db5481ffecebbc37ad` and independently calculated SHA256 `069306ccb994e318c8c2a401630c4f0d4af4c290612d8c78b8145f7d20df62de`. Zenodo lists the archive under **CC BY 4.0**; this adaptation retains it, as well as original author's credit. The [fixed GitHub source tree](https://github.com/nuodeng33/open-math-lean-studies/tree/3f64333b89b684544f574144e7d41503013deb8b/NeuralNetworkResearch/release/lean-2026-12-16/mais-o3) contains the original source package.

The nine underlying real algebraic elimination sources are credited to the published original [upstream development](https://github.com/nuodeng33/open-math-lean-studies/tree/942a443e9148528cafe9153993db879b139eb929/NeuralNetworkResearch/Formal); `QETools` adapts a finite tuple binder used in O4. The earlier research snapshot is historical, not the exact input of this Lean port. Mathlib and its dependencies are separately pinned upstream packages, with their own licensing intact.

This project ports the original 90 modules to Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. It adds a small split-definition helper for compatibility. Exact solver, hypotheses, numerical constants, and theorem declarations are retained. In particular the general-law criterion is limiting; finite exact algebraic decision applies to finite algebraically named inputs, and the rare-solo event provides a lower bound on the full failure probability.

## Three disjoint Comparator scopes

- Core (`comparator.o3.core.json`, 61 endpoints): radial and finite ray/finite-grid results, rank-based sufficient conditions, sample results and Gaussian obstruction.
- Matched examples (`comparator.o3.examples.json`, 16 endpoints): all four specified examples from §4.
- Finite algebraic decisions (`comparator.o3.algebraic.json`, six endpoints): effective decision and a rational-name proof-level output; no performance or generic executable claim.

All three configurations point to the original `O3Release` solution. Each contains its own statement-only Challenge; proof placeholders there are not imported by the solution. The union is exactly the original 83 checked names. The 4.37 port replay used Lean `--trust=0` and the pinned standard axioms; local source and type checks are not a claim of official Palomar verification. Use the pinned `O3 Palomar mechanical preflight` action to check each exact configuration and compare it against its solution.

AI assisted exploration, proof development, verification, and porting under the author's direction. This is not a statement of human peer review.
