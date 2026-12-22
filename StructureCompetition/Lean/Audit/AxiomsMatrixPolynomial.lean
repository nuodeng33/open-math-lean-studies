module

public import StructureCompetition.MatrixPolynomial

/-!
# Axiom Audit — Matrix Polynomials (P3: `StructureCompetition/MATRIX-POLYNOMIAL.md`)

Prints the exact axioms used by every main theorem and key lemma in
`StructureCompetition.MatrixPolynomial`.
Only the three standard Lean/Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`)
are permitted.
-/

open StructureCompetition.MatrixPolynomial

-- MultisetCounting
#print axioms exists_minCover
#print axioms greedy_witnesses_Icc
#print axioms greedy_witnesses_univ
#print axioms card_monoWord
#print axioms card_sphereMonoWord
#print axioms mem_sorted_word_of_monotone_intervals
#print axioms card_block_monoWords
#print axioms card_monoWord_le_pow

-- ScalarBranches
#print axioms OddPosLeadPoly.branch_monotonicity
#print axioms OddPosLeadPoly.even_numExtr
#print axioms OddPosLeadPoly.increasing_branches_cover_univ
#print axioms OddPosLeadPoly.closedRange_covers_univ
#print axioms OddPosLeadPoly.tau_pos
#print axioms OddPosLeadPoly.tau_le_half_deg_succ
#print axioms OddPosLeadPoly.strategyCount_le_degree_bound
#print axioms OddPosLeadPoly.cubicPoly_zero_tau
#print axioms OddPosLeadPoly.cubicPoly_pos_tau

-- SharpDegreeBound
#print axioms exists_sharp_odd_poly
#print axioms sharp_strategyCount_degree_bound

-- SpectralLocus
#print axioms HermitianMat.spectral_eq_conj_sortedDiag
#print axioms HermitianMat.weyl_ineq
#print axioms continuous_matPoly
#print axioms surjective_matPoly

-- MatrixOpenLocus (§1 Lemma 1)
#print axioms isOpen_isSpectralOpen
#print axioms isSpectralOpen_subset_robustLocus
#print axioms openLocus_matPoly_eq
#print axioms robustLocus_matPoly_eq
#print axioms robustLocus_eq_openLocus_matPoly

-- MatrixComponents (§1 Lemma 2 & Eq. (2))
#print axioms exists_joined_diagonal_unitary
#print axioms isPathConnected_wordFiber
#print axioms componentWord_bijective
#print axioms finite_connectedComponents_matPoly
#print axioms closedOutput_component_eq

-- OperatorNorm (§4 & §5 Eqs. (4)–(5))
#print axioms isClosed_isHermitian
#print axioms sortedEig_mem_enlarge_of_strategyErr_le
#print axioms strategyErr_le_of_monotone_enlarge
#print axioms exists_ordered_minCover_Icc
#print axioms W_le_iff_ball
#print axioms W_le_iff_sphere_of_two_le
#print axioms W_le_sphere_of_tau_eq_one
#print axioms cubic_private_schatten_targets

-- Main (§2 Flagship Main Theorem Eq. (1))
#print axioms strategyErr_withNorm_bounds
#print axioms W_withNorm_bounds
#print axioms W_inf_withNorm_eq_zero_of_eq_zero
#print axioms exists_threshold_radius
#print axioms exact_global_strategy_count
#print axioms flagship_main_theorem
#print axioms flagship_main_theorem_any_norm
#print axioms stableCore_matPoly_eq_robustLocus
#print axioms flagship_presentation_minimality
#print axioms flagship_degree_bound
#print axioms flagship_sharp_degree_bound
