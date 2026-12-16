# IE-28: end-to-end Lean Theorem 1

Original artifact: `IE28.pdf`, Git blob `0c3addfcf2db49ee68f33a7b8435a5bdb9d82fdc`, public source `nuodeng33/open-math-lean-studies@3b6792e316c3b621a1d75a08a305ac69f35feaeb`, DOI `10.5281/zenodo.25223946`. This Lean formalization does not change that release.

## Exact acceptance endpoint

`IE28.theorem_one` on `Fin (n+1)` for every stage count `n+1 ≥ 12` gives a nonempty relatively open set of strictly increasing positive real nodes with last node 1. The same set has a dyadic member (common power-of-two denominator) and a positive lower bound uniform over all its nodes and every positive real diagonal. The matrix is the complexification of the actual Lagrange-cardinal integration matrix with diagonal left preconditioner, not a surrogate. `rootRadius` takes the supremum of norms of complex characteristic roots. No least stage count or result at orders <12 is claimed. The optional alternative Appendix A calculation is not used: §3.1's exact sign is proved by the main route, with exact algebraic Krylov certificates.

## Dependency spine

- §1: `collocationQ`, `physical_stiff_radius`, exact support and compactness; actual integral matrix, physical nodal inverse, and change of basis.
- §2: `separated_ordinary_to_eleven`, `separated_ordinary_eleven`; rigidity and proper principal minors, with exact table checks and full quadrant error bounds.
- §3: `physical_compression_exists_unique`, `compressed_full_limit`, and `physicalK_det`; exact compression determinant and positive branch uniqueness. `eleven_physical_negative_mark` connects the verified coalescent coefficient arithmetic and actual analytic branch to the exact physical mark.
- §4: `K_border_seq_cluster` from genuine distant-node matrices; nonnegative limits are shown strictly positive by the nonzero limiting determinant, and the last weight tends to (1/(m+1)) on the extracted subsequence. `K_border_exact_last_det` and `K_border_mark_limit` implement (6) including a singular top-left block. `twelve_node_obstruction` instantiates the resulting sign contradiction and preserves all physical principal minors.
- §5: `normalized_obstruction_all`, `normalized_chamber_stiff_gap_dyadic`, and `theorem_one`; actual normalization and induction, then open/positive uniform spectral gap and density. 

## Reproduce

See [README](README.md) for the locked serial replay. [REPLAY.txt](REPLAY.txt) gives the exact dependency order.
