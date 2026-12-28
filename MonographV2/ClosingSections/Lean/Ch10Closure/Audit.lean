import Ch10Closure.FirstFactorMinor
import Ch10Closure.PairGuardsExact
import Ch10Closure.GenericFiniteFibers
import Ch10Closure.IsolatedGapModel
import Ch10Closure.PromotionFullRank

/-!
# Chapter 10 (§10.8 & §10.11) Closure Audit

Formal `#check` and `#print axioms` audit for every headline theorem across:
1. `Ch10Closure.FirstFactorMinor` (§10.8, pp. 260–261)
2. `Ch10Closure.PairGuardsExact` (§10.8, pp. 263–267)
3. `Ch10Closure.GenericFiniteFibers` (§10.11 algebraic/topological engine)
4. `Ch10Closure.IsolatedGapModel` (§10.11, pp. 281–286)
5. `Ch10Closure.PromotionFullRank` (§10.11, pp. 284–286)
-/

-- Part A1: §10.8 First-factor 23×23 derivative minor = -4032 (pp. 260–261)
#check Ch10Closure.FirstFactorMinor.hasDerivAt_firstFactorCoord
#check Ch10Closure.FirstFactorMinor.first_factor_derivative_minor_eq_neg_4032
#check Ch10Closure.FirstFactorMinor.first_factor_real_jacobian_det
#check Ch10Closure.FirstFactorMinor.first_factor_real_jacobian_det_ne_zero

#print axioms Ch10Closure.FirstFactorMinor.hasDerivAt_firstFactorCoord
#print axioms Ch10Closure.FirstFactorMinor.first_factor_derivative_minor_eq_neg_4032
#print axioms Ch10Closure.FirstFactorMinor.first_factor_real_jacobian_det
#print axioms Ch10Closure.FirstFactorMinor.first_factor_real_jacobian_det_ne_zero

-- Part A2: §10.8 Guard margins on p. 267 witness + interval enclosure soundness (pp. 263–267)
#check Ch10Closure.PairGuardsExact.witness_laurent_identity
#check Ch10Closure.PairGuardsExact.witness_p267_exact_values_and_margins
#check Ch10Closure.PairGuardsExact.scaledMargin_abs
#check Ch10Closure.PairGuardsExact.pair_guard_margins_from_enclosure

#print axioms Ch10Closure.PairGuardsExact.witness_laurent_identity
#print axioms Ch10Closure.PairGuardsExact.witness_p267_exact_values_and_margins
#print axioms Ch10Closure.PairGuardsExact.scaledMargin_abs
#print axioms Ch10Closure.PairGuardsExact.pair_guard_margins_from_enclosure

-- Part B0: Unconditional generic finite fibers & thin-image engine
#check Ch10Closure.GenericFiniteFibers.algebraicIndependent_of_jacobian_det_ne_zero
#check Ch10Closure.GenericFiniteFibers.not_algebraicIndependent_of_gt
#check Ch10Closure.GenericFiniteFibers.exists_nonzero_relation_of_gt
#check Ch10Closure.GenericFiniteFibers.isOpen_and_dense_nonzero_locus
#check Ch10Closure.GenericFiniteFibers.generic_finite_fibers_of_jacobian_det_ne_zero
#check Ch10Closure.GenericFiniteFibers.thin_closure_range_of_lt

#print axioms Ch10Closure.GenericFiniteFibers.algebraicIndependent_of_jacobian_det_ne_zero
#print axioms Ch10Closure.GenericFiniteFibers.not_algebraicIndependent_of_gt
#print axioms Ch10Closure.GenericFiniteFibers.exists_nonzero_relation_of_gt
#print axioms Ch10Closure.GenericFiniteFibers.isOpen_and_dense_nonzero_locus
#print axioms Ch10Closure.GenericFiniteFibers.generic_finite_fibers_of_jacobian_det_ne_zero
#print axioms Ch10Closure.GenericFiniteFibers.thin_closure_range_of_lt

-- Part B1: §10.11 Comparison model (F1)–(F7), shift gauge invariance, thin images (pp. 281–286)
#check Ch10Closure.IsolatedGapModel.shift_gauge_invariant
#check Ch10Closure.IsolatedGapModel.f3_relation_1
#check Ch10Closure.IsolatedGapModel.f3_relation_2
#check Ch10Closure.IsolatedGapModel.f3_relation_3
#check Ch10Closure.IsolatedGapModel.f7_first_drop_eq
#check Ch10Closure.IsolatedGapModel.f7_first_drop_neg
#check Ch10Closure.IsolatedGapModel.f7_second_drop_eq
#check Ch10Closure.IsolatedGapModel.f7_second_drop_neg
#check Ch10Closure.IsolatedGapModel.ext32to44_gauge_covering
#check Ch10Closure.IsolatedGapModel.ext44to56_gauge_covering
#check Ch10Closure.IsolatedGapModel.ext32to44to56_gauge_covering
#check Ch10Closure.IsolatedGapModel.ext32to44_thin_image
#check Ch10Closure.IsolatedGapModel.ext32to44to56_thin_image

#print axioms Ch10Closure.IsolatedGapModel.shift_gauge_invariant
#print axioms Ch10Closure.IsolatedGapModel.f3_relation_1
#print axioms Ch10Closure.IsolatedGapModel.f3_relation_2
#print axioms Ch10Closure.IsolatedGapModel.f3_relation_3
#print axioms Ch10Closure.IsolatedGapModel.f7_first_drop_eq
#print axioms Ch10Closure.IsolatedGapModel.f7_first_drop_neg
#print axioms Ch10Closure.IsolatedGapModel.f7_second_drop_eq
#print axioms Ch10Closure.IsolatedGapModel.f7_second_drop_neg
#print axioms Ch10Closure.IsolatedGapModel.ext32to44_gauge_covering
#print axioms Ch10Closure.IsolatedGapModel.ext44to56_gauge_covering
#print axioms Ch10Closure.IsolatedGapModel.ext32to44to56_gauge_covering
#print axioms Ch10Closure.IsolatedGapModel.ext32to44_thin_image
#print axioms Ch10Closure.IsolatedGapModel.ext32to44to56_thin_image

-- Part B2: §10.11 Exact (F8) witness determinants mod 1009 & unconditional generic finite fibers at 44 → 56 (pp. 284–286)
#check Ch10Closure.PromotionFullRank.f8_det_k3_a1
#check Ch10Closure.PromotionFullRank.f8_det_k3_a2
#check Ch10Closure.PromotionFullRank.f8_det_k4_a1
#check Ch10Closure.PromotionFullRank.f8_det_k4_a2
#check Ch10Closure.PromotionFullRank.ext44to56_jacobian_det_ne_zero_a1
#check Ch10Closure.PromotionFullRank.ext44to56_generic_finite_fibers_a1
#check Ch10Closure.PromotionFullRank.ext44to56_jacobian_det_ne_zero_a2
#check Ch10Closure.PromotionFullRank.ext44to56_generic_finite_fibers_a2

#print axioms Ch10Closure.PromotionFullRank.f8_det_k3_a1
#print axioms Ch10Closure.PromotionFullRank.f8_det_k3_a2
#print axioms Ch10Closure.PromotionFullRank.f8_det_k4_a1
#print axioms Ch10Closure.PromotionFullRank.f8_det_k4_a2
#print axioms Ch10Closure.PromotionFullRank.ext44to56_jacobian_det_ne_zero_a1
#print axioms Ch10Closure.PromotionFullRank.ext44to56_generic_finite_fibers_a1
#print axioms Ch10Closure.PromotionFullRank.ext44to56_jacobian_det_ne_zero_a2
#print axioms Ch10Closure.PromotionFullRank.ext44to56_generic_finite_fibers_a2
