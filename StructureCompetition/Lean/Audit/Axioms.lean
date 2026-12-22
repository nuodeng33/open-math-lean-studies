module

public import StructureCompetition

/-!
# Axiom Audit

Prints the exact axioms used by every main theorem in `StructureCompetition`.
Only the three standard Lean/Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`)
are permitted.
-/

open StructureCompetition

-- §1
#print axioms lipschitzWith_strategyErr
#print axioms lipschitzWith_menuPointErr
#print axioms exists_max_menuPointErr
#print axioms exists_max_infDist_globalClosure
#print axioms W_antitone
#print axioms tendsto_W_atTop
#print axioms nonattainment_example
#print axioms arbitrary_split_example
#print axioms exists_attaining_menu
#print axioms W_le_iff_closed_nbhd_cover
#print axioms W_inf_eq_zero_and_W_one_pos_iff
#print axioms private_target_characterization
#print axioms W_eq_of_mutual_domination
#print axioms exists_maximal_closedAttainable

-- §2
#print axioms isOpenMap_restrictToTarget_robustLocus
#print axioms subset_robustLocus_of_isOpen_isOpenMap
#print axioms theorem1_component_isOpen_isPathConnected
#print axioms theorem1_closed_outputs_cover
#print axioms theorem1_maximal_strategies
#print axioms theorem2_openLocus_comp
#print axioms theorem2_robustLocus_comp
#print axioms theorem2_component_maps_into
#print axioms theorem2_errors
#print axioms component_surj_of_connected_fibers
#print axioms component_surj_of_isProperMap
#print axioms component_surj_of_isProperMap_locallyConnected
#print axioms component_surj_of_isCoveringMap
#print axioms open_surjective_counterexample

-- §3
#print axioms RealNorm.equiv_ambient
#print axioms comparable_norms_error_le
#print axioms theorem3_norm_robust_strict_advantage
#print axioms boundary_smooth_norm_iff_span
#print axioms smooth_norm_strict_advantage_of_span
#print axioms W_perturbation_bound
#print axioms W_inf_perturbation_bound
#print axioms Gamma_perturbation_bound
#print axioms infDist_eq_inter_closedBall_two
#print axioms cubic_zero_robustLocus
#print axioms cubic_perturbation_counterexample
