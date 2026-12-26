# TR-10 proof and certificate review

A second independent OpenAI Codex agent reviewed revision `7e945ff1b9c9e026ce55971f58606236fc601bec` on 26 December 2026. The reviewer had no implementation role. This record summarizes the findings.

**Verdict.** The reviewer found no material mathematical or certificate defect.

The reviewer traced the degree-three expansion and the continuous remainder in `Cubic/Upper/Arc.lean`. The local models certify identities for a common family of approximants. The review followed `escape_of_symBorder` through `initial`, `fits_limit`, `raw_labels`, `exclude_collision`, `matched` and `escape_of_matched`. The surviving flattening minor gives eventual regularity. Normalizing in a common affine coordinate turns a collision into a forbidden nonradial tangent. Joint normalization of the weights with 1 permits unbounded coefficients.

In `Cubic/Local/Germs.lean` and `runOfEscape`, ultrafilter limits give comparability of divisibility and preserve the nonzero infinitesimal scale. The argument covers arbitrary convergence rates. The three readouts in `mixed_product` share the two distant marks. This lets `trace_zero` contradict the certified period.

The agent independently decoded the packed tables using integer arithmetic and checked 2088 contiguous leaf intervals in 20 tests. The check included 36860 incidences, 18430 pairs of opposite triangles, clique and protected-star conditions, cochains, dual elimination and 55290 wheel arcs. Exact rational recomputation left no residual key in any of the four coefficient arrays. The four counts of nonzero contributions were 184300, 529120, 1898362 and 535151. The agent recovered the cup sum −6, five selected periods 1, 1, 1, −1, −1 and mixed entries 27/2, −33, 21. Of the 9215 retained coordinates, 1425 are vertices and 7790 are auxiliary labels. The agent checked the connection between the pivot condition, slice independence and preservation of both thresholds.

The reviewer checked the two certificate hashes and relevant pinned Mathlib lemmas. No source-level trust bypass was identified. The full project closure includes 201 modules. The `Entrywise` closure consists of 129 modules and has no dependency on StructureCompetition. The verifier uses pinned prebuilt external libraries for compilation. Its additional empty-environment replay uses the `--fresh` option.

This review did not run Lean, inspect other verification logs or run a sandboxed Comparator. It was conducted by an AI agent and carries no claim of human peer review.
