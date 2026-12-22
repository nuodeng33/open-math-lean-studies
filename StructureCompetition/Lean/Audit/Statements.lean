module

public import StructureCompetition

/-!
# Audit Statement Ledger

Re-exports and pins the exact type signatures of every main theorem in
`StructureCompetition` corresponding to `StructureCompetition/INTRINSIC.md`.
-/

@[expose] public section

namespace Audit

open StructureCompetition

-- §1: Menu errors, Lipschitzness, attainment, monotonicity, convergence, examples
#check @lipschitzWith_strategyErr
#check @lipschitzWith_menuPointErr
#check @lipschitzWith_infDist_globalClosure
#check @exists_max_menuPointErr
#check @exists_max_infDist_globalClosure
#check @W_antitone
#check @tendsto_W_atTop
#check @nonattainment_example
#check @arbitrary_split_example

-- §1: Finite-family covering, private targets, inclusion-maximal reduction
#check @exists_attaining_menu
#check @W_le_iff_closed_nbhd_cover
#check @W_inf_eq_zero_and_W_one_pos_iff
#check @private_target_characterization
#check @W_eq_of_mutual_domination
#check @exists_maximal_closedAttainable

-- §2: Open locus, robust locus, Theorem 1 (Maximal Strategies)
#check @isOpenMap_restrictToTarget_robustLocus
#check @subset_robustLocus_of_isOpen_isOpenMap
#check @theorem1_component_isOpen_isPathConnected
#check @theorem1_closed_outputs_cover
#check @theorem1_maximal_strategies

-- §2: Theorem 2 (Presentation Invariance) & three sufficient conditions + counterexample
#check @theorem2_openLocus_comp
#check @theorem2_robustLocus_comp
#check @theorem2_component_maps_into
#check @theorem2_errors
#check @component_surj_of_connected_fibers
#check @component_surj_of_isProperMap
#check @component_surj_of_isProperMap_locallyConnected
#check @component_surj_of_isCoveringMap
#check @open_surjective_counterexample

-- §3: Theorem 3 (Norm-Robust Strict Advantage), Smooth-Norm Boundary, Comparable Norms
#check @RealNorm.equiv_ambient
#check @comparable_norms_error_le
#check @theorem3_norm_robust_strict_advantage
#check @boundary_smooth_norm_iff_span
#check @smooth_norm_strict_advantage_of_span

-- §3: Perturbation stability, Radius-2 truncation, Cubic perturbation counterexample
#check @W_perturbation_bound
#check @W_inf_perturbation_bound
#check @Gamma_perturbation_bound
#check @infDist_eq_inter_closedBall_two
#check @cubic_zero_robustLocus
#check @cubic_perturbation_counterexample

end Audit
