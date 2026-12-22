module

public import StructureCompetition.CubicMenus

-- Every public lemma and theorem in this chapter.

-- Balanced.lean
#print axioms StructureCompetition.CubicMenus.high_flat_exact
#print axioms StructureCompetition.CubicMenus.low_flat_exact
#print axioms StructureCompetition.CubicMenus.menuValue_tight
#print axioms StructureCompetition.CubicMenus.diag_on_sphere
#print axioms StructureCompetition.CubicMenus.gap_balanced

-- Bisection.lean
#print axioms StructureCompetition.CubicMenus.bisect_count
#print axioms StructureCompetition.CubicMenus.bisect_correct
#print axioms StructureCompetition.CubicMenus.lastTrue_correct

-- Bottleneck.lean
#print axioms StructureCompetition.CubicMenus.CutPath.mem_menu
#print axioms StructureCompetition.CubicMenus.CutPath.node_mem
#print axioms StructureCompetition.CubicMenus.CutPath.nonempty
#print axioms StructureCompetition.CubicMenus.CutPath.card
#print axioms StructureCompetition.CubicMenus.CutPath.ofMenu_menu
#print axioms StructureCompetition.CubicMenus.CutPath.first_least
#print axioms StructureCompetition.CubicMenus.CutPath.last_greatest
#print axioms StructureCompetition.CubicMenus.CutPath.adjacent_iff
#print axioms StructureCompetition.CubicMenus.CutPath.pathCosts_eq
#print axioms StructureCompetition.CubicMenus.CutPath.path_maximum
#print axioms StructureCompetition.CubicMenus.pathBottlenecks_eq_menuCosts
#print axioms StructureCompetition.CubicMenus.pathBottlenecks_finite
#print axioms StructureCompetition.CubicMenus.cubic_path_minimum

-- BottleneckEdges.lean
#print axioms StructureCompetition.CubicMenus.isolatedEndMenu_nonempty
#print axioms StructureCompetition.CubicMenus.isolatedGapMenu_nonempty
#print axioms StructureCompetition.CubicMenus.isolatedEndMenu_test_iff
#print axioms StructureCompetition.CubicMenus.isolatedGapMenu_adjacent
#print axioms StructureCompetition.CubicMenus.isolatedGapMenu_test_iff
#print axioms StructureCompetition.CubicMenus.menuValue_greatest_success
#print axioms StructureCompetition.CubicMenus.endValue_isGreatest
#print axioms StructureCompetition.CubicMenus.gapValue_isGreatest
#print axioms StructureCompetition.CubicMenus.endValue_eq_zero_iff
#print axioms StructureCompetition.CubicMenus.gapValue_eq_zero_iff
#print axioms StructureCompetition.CubicMenus.endValue_full
#print axioms StructureCompetition.CubicMenus.gapValue_one_step
#print axioms StructureCompetition.CubicMenus.menuValue_bottleneck

-- BottleneckOptima.lean
#print axioms StructureCompetition.CubicMenus.endValue_tight
#print axioms StructureCompetition.CubicMenus.gapValue_tight
#print axioms StructureCompetition.CubicMenus.gapValue_optimum
#print axioms StructureCompetition.CubicMenus.endValue_optimum

-- BottleneckPresentations.lean
#print axioms StructureCompetition.CubicMenus.compact_presentation_comparison
#print axioms StructureCompetition.CubicMenus.matrix_presentation_comparison
#print axioms StructureCompetition.CubicMenus.block_presentation_comparison
#print axioms StructureCompetition.CubicMenus.block_sphere_nonempty
#print axioms StructureCompetition.CubicMenus.compact_presentation_minimum
#print axioms StructureCompetition.CubicMenus.compact_presentation_threshold
#print axioms StructureCompetition.CubicMenus.matrix_presentation_minimum
#print axioms StructureCompetition.CubicMenus.block_presentation_minimum
#print axioms StructureCompetition.CubicMenus.matrix_presentation_curves
#print axioms StructureCompetition.CubicMenus.block_presentation_curves
#print axioms StructureCompetition.CubicMenus.cubic_zero_extended_minimum
#print axioms StructureCompetition.CubicMenus.cubic_extended_advantage

-- BottleneckPrivate.lean
#print axioms StructureCompetition.CubicMenus.flat_component_iff
#print axioms StructureCompetition.CubicMenus.private_sphere_unique
#print axioms StructureCompetition.CubicMenus.private_sphere_excludes_nonmaximal
#print axioms StructureCompetition.CubicMenus.flat_sphere_all_cuts
#print axioms StructureCompetition.CubicMenus.private_sphere_unique_iff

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

-- Comparisons.lean
#print axioms StructureCompetition.CubicMenus.realOracle_correct
#print axioms StructureCompetition.CubicMenus.sign_search
#print axioms StructureCompetition.CubicMenus.checkEnd_correct
#print axioms StructureCompetition.CubicMenus.searchPair_correct
#print axioms StructureCompetition.CubicMenus.checkEdge_correct

-- Cost.lean
#print axioms StructureCompetition.CubicMenus.level_gt
#print axioms StructureCompetition.CubicMenus.cost_nonneg
#print axioms StructureCompetition.CubicMenus.tail_at_level
#print axioms StructureCompetition.CubicMenus.signCost_le_iff
#print axioms StructureCompetition.CubicMenus.positive_mass_of_tail
#print axioms StructureCompetition.CubicMenus.signCost_of_tail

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

-- Excess.lean
#print axioms StructureCompetition.CubicMenus.excessMass_nonneg
#print axioms StructureCompetition.CubicMenus.excessMass_zero
#print axioms StructureCompetition.CubicMenus.excessMass_power
#print axioms StructureCompetition.CubicMenus.weighted_root_power
#print axioms StructureCompetition.CubicMenus.excessMass_jensen
#print axioms StructureCompetition.CubicMenus.convexOn_excessMass

-- FirstMin.lean
#print axioms StructureCompetition.CubicMenus.FirstMinimum.antitone
#print axioms StructureCompetition.CubicMenus.FirstMinimum.monotone
#print axioms StructureCompetition.CubicMenus.FirstMinimum.le
#print axioms StructureCompetition.CubicMenus.FirstMinimum.strict_before
#print axioms StructureCompetition.CubicMenus.firstMinBy_correct
#print axioms StructureCompetition.CubicMenus.firstMin_correct
#print axioms StructureCompetition.CubicMenus.signCost_falling
#print axioms StructureCompetition.CubicMenus.sign_firstMin
#print axioms StructureCompetition.CubicMenus.sign_min_bracket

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

-- Flatten.lean
#print axioms StructureCompetition.CubicMenus.tailEnergy_le_prefix_average
#print axioms StructureCompetition.CubicMenus.tailEnergy_prefix
#print axioms StructureCompetition.CubicMenus.flatten_tail

-- Folds.lean
#print axioms StructureCompetition.CubicMenus.cubic_extrema
#print axioms StructureCompetition.CubicMenus.cubic_critical_values
#print axioms StructureCompetition.CubicMenus.cubic_band
#print axioms StructureCompetition.CubicMenus.mem_cubic_range
#print axioms StructureCompetition.CubicMenus.mem_cubic_openRange
#print axioms StructureCompetition.CubicMenus.cubic_all_words
#print axioms StructureCompetition.CubicMenus.cubic_component_count

-- Greedy.lean
#print axioms StructureCompetition.CubicMenus.signCost_mono
#print axioms StructureCompetition.CubicMenus.endViolation_mono
#print axioms StructureCompetition.CubicMenus.gapViolation_mono
#print axioms StructureCompetition.CubicMenus.no_gap_one_step
#print axioms StructureCompetition.CubicMenus.end_at_n
#print axioms StructureCompetition.CubicMenus.farthest_ok
#print axioms StructureCompetition.CubicMenus.le_farthest
#print axioms StructureCompetition.CubicMenus.startCut_ok
#print axioms StructureCompetition.CubicMenus.le_startCut
#print axioms StructureCompetition.CubicMenus.end_ok_iff_start
#print axioms StructureCompetition.CubicMenus.jump_ok
#print axioms StructureCompetition.CubicMenus.le_jump
#print axioms StructureCompetition.CubicMenus.jump_ge
#print axioms StructureCompetition.CubicMenus.jump_progress
#print axioms StructureCompetition.CubicMenus.jump_mono
#print axioms StructureCompetition.CubicMenus.greedy_mono
#print axioms StructureCompetition.CubicMenus.chosen_card_le

-- GreedyProof.lean
#print axioms StructureCompetition.CubicMenus.first_chosen
#print axioms StructureCompetition.CubicMenus.last_chosen
#print axioms StructureCompetition.CubicMenus.chosen_edges
#print axioms StructureCompetition.CubicMenus.chosen_valid_iff
#print axioms StructureCompetition.CubicMenus.jump_passes_next
#print axioms StructureCompetition.CubicMenus.remaining_card
#print axioms StructureCompetition.CubicMenus.greedy_iff
#print axioms StructureCompetition.CubicMenus.cubic_greedy_iff

-- LimitBound.lean
#print axioms StructureCompetition.CubicMenus.normCut_mono_height
#print axioms StructureCompetition.CubicMenus.normCut_always_nonempty
#print axioms StructureCompetition.CubicMenus.norm_clipMatrix_zero_le
#print axioms StructureCompetition.CubicMenus.dist_clipMatrix_zero_le
#print axioms StructureCompetition.CubicMenus.normCut_approx_zero
#print axioms StructureCompetition.CubicMenus.hausdorffDist_normCut_ball_le
#print axioms StructureCompetition.CubicMenus.normCut_error_diff
#print axioms StructureCompetition.CubicMenus.W_normCut_diff
#print axioms StructureCompetition.CubicMenus.tendstoUniformly_hausdorffDist_normCut
#print axioms StructureCompetition.CubicMenus.tendstoUniformly_normCut_error
#print axioms StructureCompetition.CubicMenus.menuErr_normCut_diff
#print axioms StructureCompetition.CubicMenus.tendstoUniformly_W_normCut

-- LimitCubic.lean
#print axioms StructureCompetition.CubicMenus.cubic_zero_robust
#print axioms StructureCompetition.CubicMenus.cubic_zero_components
#print axioms StructureCompetition.CubicMenus.cubic_zero_output
#print axioms StructureCompetition.CubicMenus.cubic_zero_one_strategy
#print axioms StructureCompetition.CubicMenus.cubic_zero_errors
#print axioms StructureCompetition.CubicMenus.cubic_zero_presentation_isLeast
#print axioms StructureCompetition.CubicMenus.cubic_square_error_bound
#print axioms StructureCompetition.CubicMenus.cubic_uniform_limit
#print axioms StructureCompetition.CubicMenus.cubic_tendsto_squareEffective
#print axioms StructureCompetition.CubicMenus.cubic_full_capacity

-- LimitRadial.lean
#print axioms StructureCompetition.CubicMenus.smul_mem_normCut
#print axioms StructureCompetition.CubicMenus.strategyErr_normCut_smul_le
#print axioms StructureCompetition.CubicMenus.normCut_radial_witness
#print axioms StructureCompetition.CubicMenus.menuErr_normCut_eq_sphere
#print axioms StructureCompetition.CubicMenus.W_normCut_eq_sphere

-- LimitSignature.lean
#print axioms StructureCompetition.CubicMenus.cut_zero_iff_sigFamily
#print axioms StructureCompetition.CubicMenus.normCut_zero_eq_sigFamily
#print axioms StructureCompetition.CubicMenus.normCut_zero_eq_squareEffective
#print axioms StructureCompetition.CubicMenus.squareEffective_sphere_threshold
#print axioms StructureCompetition.CubicMenus.squareEffective_sphere_one
#print axioms StructureCompetition.CubicMenus.squareEffective_eq_sphere
#print axioms StructureCompetition.CubicMenus.W_zero_of_full_outputs
#print axioms StructureCompetition.CubicMenus.squareEffective_stable_zero

-- LimitTransition.lean
#print axioms StructureCompetition.CubicMenus.cubic_noncommutation
#print axioms StructureCompetition.CubicMenus.cubic_noncommutation_ball_sphere
#print axioms StructureCompetition.CubicMenus.cubic_one_limit_rpow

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

-- Necessity.lean
#print axioms StructureCompetition.CubicMenus.highTail_endTest
#print axioms StructureCompetition.CubicMenus.lowTail_endTest
#print axioms StructureCompetition.CubicMenus.two_tails_gapTest
#print axioms StructureCompetition.CubicMenus.extreme_or_adjacent
#print axioms StructureCompetition.CubicMenus.test_necessary

-- Operator.lean
#print axioms StructureCompetition.CubicMenus.cubic_tauBall
#print axioms StructureCompetition.CubicMenus.cubic_operator_thresholds
#print axioms StructureCompetition.CubicMenus.cubic_operator_error

-- Optimization.lean
#print axioms StructureCompetition.CubicMenus.menuTest_iff_target
#print axioms StructureCompetition.CubicMenus.menuTest_iff_error
#print axioms StructureCompetition.CubicMenus.menuValue_isGreatest
#print axioms StructureCompetition.CubicMenus.menuValue_eq
#print axioms StructureCompetition.CubicMenus.menuCosts_finite
#print axioms StructureCompetition.CubicMenus.menuCosts_least
#print axioms StructureCompetition.CubicMenus.cubic_finite_optimization

-- PairMin.lean
#print axioms StructureCompetition.CubicMenus.bind_diff
#print axioms StructureCompetition.CubicMenus.binding_falling
#print axioms StructureCompetition.CubicMenus.capped_le
#print axioms StructureCompetition.CubicMenus.bind_optimal
#print axioms StructureCompetition.CubicMenus.combineMin_correct
#print axioms StructureCompetition.CubicMenus.pairMin_correct

-- Prefixes.lean
#print axioms StructureCompetition.CubicMenus.drop_nonneg
#print axioms StructureCompetition.CubicMenus.positive_of_drop
#print axioms StructureCompetition.CubicMenus.drop_sum
#print axioms StructureCompetition.CubicMenus.drop_total
#print axioms StructureCompetition.CubicMenus.weight_nonneg
#print axioms StructureCompetition.CubicMenus.weight_sum
#print axioms StructureCompetition.CubicMenus.prefix_reconstruct

-- Presentations.lean
#print axioms StructureCompetition.CubicMenus.extendedW_empty
#print axioms StructureCompetition.CubicMenus.extendedW_lower
#print axioms StructureCompetition.CubicMenus.extendedW_finite
#print axioms StructureCompetition.CubicMenus.extended_cubic_values
#print axioms StructureCompetition.CubicMenus.extended_cubic_minimality
#print axioms StructureCompetition.CubicMenus.all_presentations

-- Search.lean
#print axioms StructureCompetition.CubicMenus.charged_correct
#print axioms StructureCompetition.CubicMenus.chargedLast_correct
#print axioms StructureCompetition.CubicMenus.startBy_correct
#print axioms StructureCompetition.CubicMenus.jumpBy_correct

-- Shortest.lean
#print axioms StructureCompetition.CubicMenus.greedy_reaches
#print axioms StructureCompetition.CubicMenus.stop_exists
#print axioms StructureCompetition.CubicMenus.stopIndex_le_iff
#print axioms StructureCompetition.CubicMenus.stopIndex_le_n
#print axioms StructureCompetition.CubicMenus.shortest_isLeast
#print axioms StructureCompetition.CubicMenus.optimalCuts_correct

-- Signs.lean
#print axioms StructureCompetition.CubicMenus.positiveMass_nonneg
#print axioms StructureCompetition.CubicMenus.negativeMass_nonneg
#print axioms StructureCompetition.CubicMenus.positiveMass_anti
#print axioms StructureCompetition.CubicMenus.negativeMass_anti
#print axioms StructureCompetition.CubicMenus.split_mass
#print axioms StructureCompetition.CubicMenus.excessMass_max
#print axioms StructureCompetition.CubicMenus.highTail_energy
#print axioms StructureCompetition.CubicMenus.lowTail_energy
#print axioms StructureCompetition.CubicMenus.positive_at_slot
#print axioms StructureCompetition.CubicMenus.negative_at_slot
#print axioms StructureCompetition.CubicMenus.highTail_anti
#print axioms StructureCompetition.CubicMenus.lowTail_anti
#print axioms StructureCompetition.CubicMenus.highTail_nonneg
#print axioms StructureCompetition.CubicMenus.lowTail_nonneg

-- Slope.lean
#print axioms StructureCompetition.CubicMenus.realCost_nat
#print axioms StructureCompetition.CubicMenus.realCost_hasDerivAt
#print axioms StructureCompetition.CubicMenus.costSlope_le_of_right_nonpos
#print axioms StructureCompetition.CubicMenus.signCost_step
#print axioms StructureCompetition.CubicMenus.signCost_diff
#print axioms StructureCompetition.CubicMenus.slope_neg_iff

-- Solver.lean
#print axioms StructureCompetition.CubicMenus.cutList_step
#print axioms StructureCompetition.CubicMenus.runBy_correct
#print axioms StructureCompetition.CubicMenus.solveBy_spec
#print axioms StructureCompetition.CubicMenus.cutList_finset
#print axioms StructureCompetition.CubicMenus.solveBy_correct

-- Strict.lean
#print axioms StructureCompetition.CubicMenus.signCost_continuous
#print axioms StructureCompetition.CubicMenus.signCost_strict
#print axioms StructureCompetition.CubicMenus.exists_larger_test
#print axioms StructureCompetition.CubicMenus.endViolation_iff
#print axioms StructureCompetition.CubicMenus.gapViolation_iff
#print axioms StructureCompetition.CubicMenus.menuViolation_iff
#print axioms StructureCompetition.CubicMenus.menuViolation_iff_error
#print axioms StructureCompetition.CubicMenus.W_le_iff_noViolation

-- Sufficiency.lean
#print axioms StructureCompetition.CubicMenus.card_slots
#print axioms StructureCompetition.CubicMenus.high_flat_witness
#print axioms StructureCompetition.CubicMenus.low_flat_witness
#print axioms StructureCompetition.CubicMenus.flatWitness_of_test
#print axioms StructureCompetition.CubicMenus.flatWitness_matrix

-- Threshold.lean
#print axioms StructureCompetition.CubicMenus.hits_iff_fits
#print axioms StructureCompetition.CubicMenus.cutCount_eq_div
#print axioms StructureCompetition.CubicMenus.cutCount_gt_one_iff
#print axioms StructureCompetition.CubicMenus.cutCount_pos
#print axioms StructureCompetition.CubicMenus.lower_bound
#print axioms StructureCompetition.CubicMenus.endpointCuts_hits
#print axioms StructureCompetition.CubicMenus.endpointCuts_card
#print axioms StructureCompetition.CubicMenus.exists_hits_iff

-- Worst.lean
#print axioms StructureCompetition.CubicMenus.active_gap
#print axioms StructureCompetition.CubicMenus.worst_flat_spectrum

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
