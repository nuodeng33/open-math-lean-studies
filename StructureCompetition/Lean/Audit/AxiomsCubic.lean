module

public import StructureCompetition.CubicMenus

-- The cubic family and exact menu thresholds.

-- ClipBounds.lean
#print axioms StructureCompetition.CubicMenus.clipExcess_nonneg
#print axioms StructureCompetition.CubicMenus.dist_schattenEquiv_rpow_desc
#print axioms StructureCompetition.CubicMenus.clipExcess_sum_le_dist_rpow

-- ClipDistance.lean
#print axioms StructureCompetition.CubicMenus.clipMatrix_minimizes
#print axioms StructureCompetition.CubicMenus.strategyErr_normCut_eq_dist_clip
#print axioms StructureCompetition.CubicMenus.strategyErr_normCut_rpow_excess
#print axioms StructureCompetition.CubicMenus.clip_one_side
#print axioms StructureCompetition.CubicMenus.highTail_or_lowTail_zero
#print axioms StructureCompetition.CubicMenus.strategyErr_normCut_rpow_tails
#print axioms StructureCompetition.CubicMenus.strategyErr_normCut_eq_tails
#print axioms StructureCompetition.CubicMenus.strategyErr_normCut_rpow

-- ClipMatrix.lean
#print axioms StructureCompetition.CubicMenus.clipValues_mono
#print axioms StructureCompetition.CubicMenus.abs_sub_clipValues
#print axioms StructureCompetition.CubicMenus.sortedEig_clipMatrix
#print axioms StructureCompetition.CubicMenus.clipMatrix_mem_cut
#print axioms StructureCompetition.CubicMenus.sortedEig_diag_sort
#print axioms StructureCompetition.CubicMenus.dist_clipMatrix_rpow

-- Cover.lean
#print axioms StructureCompetition.CubicMenus.covers_iff_hits
#print axioms StructureCompetition.CubicMenus.cut_cover_threshold
#print axioms StructureCompetition.CubicMenus.private_sphere_cuts
#print axioms StructureCompetition.CubicMenus.cut_closed
#print axioms StructureCompetition.CubicMenus.cut_nonempty
#print axioms StructureCompetition.CubicMenus.cut_union

-- Cuts.lean
#print axioms StructureCompetition.CubicMenus.mem_cut_iff
#print axioms StructureCompetition.CubicMenus.cutWord_box
#print axioms StructureCompetition.CubicMenus.component_of_cut
#print axioms StructureCompetition.CubicMenus.cut_of_component
#print axioms StructureCompetition.CubicMenus.flat_private
#print axioms StructureCompetition.CubicMenus.cut_subset_iff
#print axioms StructureCompetition.CubicMenus.cubic_maximal_closed_outputs
#print axioms StructureCompetition.CubicMenus.cubic_maximal_count

-- Exact.lean
#print axioms StructureCompetition.CubicMenus.W_zero_iff_cover
#print axioms StructureCompetition.CubicMenus.sphere_mem_iff
#print axioms StructureCompetition.CubicMenus.ball_mem_iff
#print axioms StructureCompetition.CubicMenus.test_nonempty
#print axioms StructureCompetition.CubicMenus.normCut_cover_iff
#print axioms StructureCompetition.CubicMenus.normCut_zero_iff
#print axioms StructureCompetition.CubicMenus.cubic_threshold
#print axioms StructureCompetition.CubicMenus.cubic_strict_advantage
#print axioms StructureCompetition.CubicMenus.cubic_ball_sphere
#print axioms StructureCompetition.CubicMenus.small_height_count
#print axioms StructureCompetition.CubicMenus.cubic_presentation_isLeast

-- Flat.lean
#print axioms StructureCompetition.CubicMenus.card_left
#print axioms StructureCompetition.CubicMenus.card_right
#print axioms StructureCompetition.CubicMenus.flat_mono
#print axioms StructureCompetition.CubicMenus.flat_mass
#print axioms StructureCompetition.CubicMenus.flat_outliers
#print axioms StructureCompetition.CubicMenus.flat_norm
#print axioms StructureCompetition.CubicMenus.sphere_nonempty
#print axioms StructureCompetition.CubicMenus.realize_split
#print axioms StructureCompetition.CubicMenus.realize_cap

-- Folds.lean
#print axioms StructureCompetition.CubicMenus.cubic_extrema
#print axioms StructureCompetition.CubicMenus.cubic_critical_values
#print axioms StructureCompetition.CubicMenus.cubic_band
#print axioms StructureCompetition.CubicMenus.mem_cubic_range
#print axioms StructureCompetition.CubicMenus.mem_cubic_openRange
#print axioms StructureCompetition.CubicMenus.cubic_all_words
#print axioms StructureCompetition.CubicMenus.cubic_component_count

-- Mass.lean
#print axioms StructureCompetition.CubicMenus.outlierCap_le
#print axioms StructureCompetition.CubicMenus.le_outlierCap_iff
#print axioms StructureCompetition.CubicMenus.mem_hiSlots
#print axioms StructureCompetition.CubicMenus.mem_loSlots
#print axioms StructureCompetition.CubicMenus.outlier_count_le
#print axioms StructureCompetition.CubicMenus.mass_le_one_iff
#print axioms StructureCompetition.CubicMenus.outliers_on_ball
#print axioms StructureCompetition.CubicMenus.cap_eq_order_iff

-- Metric.lean
#print axioms StructureCompetition.CubicMenus.schattenEquiv_apply
#print axioms StructureCompetition.CubicMenus.eigDesc_eq_sortedEig_rev
#print axioms StructureCompetition.CubicMenus.norm_schattenEquiv
#print axioms StructureCompetition.CubicMenus.normCut_closed
#print axioms StructureCompetition.CubicMenus.normCut_nonempty
#print axioms StructureCompetition.CubicMenus.mem_normCut

-- Native.lean
#print axioms StructureCompetition.CubicMenus.cubic_loci
#print axioms StructureCompetition.CubicMenus.cubic_robust_nonempty
#print axioms StructureCompetition.CubicMenus.cubic_stable_nonempty
#print axioms StructureCompetition.CubicMenus.normCut_union
#print axioms StructureCompetition.CubicMenus.cubic_menus
#print axioms StructureCompetition.CubicMenus.cubic_presentation_minimality

-- Operator.lean
#print axioms StructureCompetition.CubicMenus.cubic_tauBall
#print axioms StructureCompetition.CubicMenus.cubic_operator_thresholds
#print axioms StructureCompetition.CubicMenus.cubic_operator_error

-- Threshold.lean
#print axioms StructureCompetition.CubicMenus.hits_iff_fits
#print axioms StructureCompetition.CubicMenus.cutCount_eq_div
#print axioms StructureCompetition.CubicMenus.cutCount_gt_one_iff
#print axioms StructureCompetition.CubicMenus.cutCount_pos
#print axioms StructureCompetition.CubicMenus.lower_bound
#print axioms StructureCompetition.CubicMenus.endpointCuts_hits
#print axioms StructureCompetition.CubicMenus.endpointCuts_card
#print axioms StructureCompetition.CubicMenus.exists_hits_iff

-- CubeHomeomorph.lean
#print axioms StructureCompetition.CubicMenus.injective_matPoly_of_strictMono
#print axioms StructureCompetition.CubicMenus.strictMono_cubicPoly_zero
#print axioms StructureCompetition.CubicMenus.cubeHomeomorph_apply
#print axioms StructureCompetition.CubicMenus.cubeHomeomorph_val
#print axioms StructureCompetition.CubicMenus.isHomeomorph_cube
#print axioms StructureCompetition.CubicMenus.cube_continuous_inverse
#print axioms StructureCompetition.CubicMenus.cubic_tendsto_cubeRoot
#print axioms StructureCompetition.CubicMenus.cube_robustLocus_eq_univ
#print axioms StructureCompetition.CubicMenus.cube_stableCore_eq_univ
#print axioms StructureCompetition.CubicMenus.cube_subsingleton_components
#print axioms StructureCompetition.CubicMenus.cube_compOutputs_eq_univ
#print axioms StructureCompetition.CubicMenus.cube_one_strategy
#print axioms StructureCompetition.CubicMenus.cube_W_R_eq_zero
#print axioms StructureCompetition.CubicMenus.cube_W_M_eq_zero

-- CubeProper.lean
#print axioms StructureCompetition.CubicMenus.cubicPoly_val
#print axioms StructureCompetition.CubicMenus.abs_eval_sortedEig_le_opNorm
#print axioms StructureCompetition.CubicMenus.isProperMap_matPoly
#print axioms StructureCompetition.CubicMenus.continuous_cubicFamily
#print axioms StructureCompetition.CubicMenus.surjective_cubicFamily
#print axioms StructureCompetition.CubicMenus.cubicPoly_norm_bound
#print axioms StructureCompetition.CubicMenus.isProperMap_cubicFamily
#print axioms StructureCompetition.CubicMenus.isProperMap_cubicPoly
#print axioms StructureCompetition.CubicMenus.range_cubicPoly
#print axioms StructureCompetition.CubicMenus.isCompact_cubic_solutions
#print axioms StructureCompetition.CubicMenus.cubic_subsequence
#print axioms StructureCompetition.CubicMenus.cubic_unbounded_zero_fiber
#print axioms StructureCompetition.CubicMenus.not_isProperMap_cubic_forget_parameter
