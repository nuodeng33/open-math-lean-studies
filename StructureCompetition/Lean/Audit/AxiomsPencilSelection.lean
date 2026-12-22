module

public import StructureCompetition.PencilSelection

-- Every public lemma and theorem in this chapter.

-- ActualProgram.lean
#print axioms StructureCompetition.PencilSelection.SelectsAt.separated
#print axioms StructureCompetition.PencilSelection.SelectsAt.plane
#print axioms StructureCompetition.PencilSelection.SelectsAt.program
#print axioms StructureCompetition.PencilSelection.SelectsAt.combination
#print axioms StructureCompetition.PencilSelection.SelectsAt.rows
#print axioms StructureCompetition.PencilSelection.IsMark.position_eq
#print axioms StructureCompetition.PencilSelection.SelectsAt.positions

-- Adjusted.lean
#print axioms StructureCompetition.PencilSelection.adjust_mem
#print axioms StructureCompetition.PencilSelection.inverseScale_eq
#print axioms StructureCompetition.PencilSelection.EndGuard.adjusted
#print axioms StructureCompetition.PencilSelection.EndGuard.adjust_scale
#print axioms StructureCompetition.PencilSelection.GoodRoot.scaled_at

-- AffineRules.lean
#print axioms StructureCompetition.PencilSelection.reciprocal_pullback
#print axioms StructureCompetition.PencilSelection.reciprocal_tail
#print axioms StructureCompetition.PencilSelection.affine_rules

-- AllDirections.lean
#print axioms StructureCompetition.PencilSelection.GoodInfinity.all_large
#print axioms StructureCompetition.PencilSelection.GoodInfinity.preserve
#print axioms StructureCompetition.PencilSelection.projective_selection
#print axioms StructureCompetition.PencilSelection.all_real_directions
#print axioms StructureCompetition.PencilSelection.preserving_the_pencil

-- Alternating.lean
#print axioms StructureCompetition.PencilSelection.alternate_eq
#print axioms StructureCompetition.PencilSelection.alternate_far
#print axioms StructureCompetition.PencilSelection.alternating_rules

-- AnalyticCrossing.lean
#print axioms StructureCompetition.PencilSelection.analytic_crossing

-- AnalyticEnd.lean
#print axioms StructureCompetition.PencilSelection.analytic_scales
#print axioms StructureCompetition.PencilSelection.GoodRoot.branch

-- AnalyticEntry.lean
#print axioms StructureCompetition.PencilSelection.EntryAnalytic.const
#print axioms StructureCompetition.PencilSelection.EntryAnalytic.offset
#print axioms StructureCompetition.PencilSelection.EntryAnalytic.scale
#print axioms StructureCompetition.PencilSelection.analytic_wedge
#print axioms StructureCompetition.PencilSelection.analytic_crossTerm
#print axioms StructureCompetition.PencilSelection.analytic_coefs
#print axioms StructureCompetition.PencilSelection.analytic_combine
#print axioms StructureCompetition.PencilSelection.analytic_fiber
#print axioms StructureCompetition.PencilSelection.analytic_rev
#print axioms StructureCompetition.PencilSelection.analytic_tail
#print axioms StructureCompetition.PencilSelection.analytic_edge

-- AnalyticHead.lean
#print axioms StructureCompetition.PencilSelection.analytic_descend
#print axioms StructureCompetition.PencilSelection.analytic_monic

-- AnalyticRows.lean
#print axioms StructureCompetition.PencilSelection.AnalyticRows.const
#print axioms StructureCompetition.PencilSelection.AnalyticRows.add
#print axioms StructureCompetition.PencilSelection.AnalyticRows.sub
#print axioms StructureCompetition.PencilSelection.AnalyticRows.scale
#print axioms StructureCompetition.PencilSelection.AnalyticRows.mul
#print axioms StructureCompetition.PencilSelection.AnalyticRows.comp
#print axioms StructureCompetition.PencilSelection.analytic_low
#print axioms StructureCompetition.PencilSelection.EntryAnalytic.rows
#print axioms StructureCompetition.PencilSelection.EntryAnalytic.error
#print axioms StructureCompetition.PencilSelection.EntryAnalytic.operand

-- AnalyticTilt.lean
#print axioms StructureCompetition.PencilSelection.analytic_tilt
#print axioms StructureCompetition.PencilSelection.TiltGuard.persistence
#print axioms StructureCompetition.PencilSelection.TiltGuard.analytic

-- Arcs.lean
#print axioms StructureCompetition.PencilSelection.arcPoint_ne
#print axioms StructureCompetition.PencilSelection.arcPoint_analytic
#print axioms StructureCompetition.PencilSelection.arcPoint_cover
#print axioms StructureCompetition.PencilSelection.compact_arcs

-- BoundedRules.lean
#print axioms StructureCompetition.PencilSelection.HomogeneousRule.bounded
#print axioms StructureCompetition.PencilSelection.projective_unit
#print axioms StructureCompetition.PencilSelection.bound_both
#print axioms StructureCompetition.PencilSelection.two_rules

-- Center.lean
#print axioms StructureCompetition.PencilSelection.Reads.old_center
#print axioms StructureCompetition.PencilSelection.Reads.center_cols
#print axioms StructureCompetition.PencilSelection.Reads.center_gauge
#print axioms StructureCompetition.PencilSelection.Reads.center_A
#print axioms StructureCompetition.PencilSelection.Reads.center_G
#print axioms StructureCompetition.PencilSelection.Reads.center_trace
#print axioms StructureCompetition.PencilSelection.Reads.trace_A
#print axioms StructureCompetition.PencilSelection.Reads.trace_G

-- Centers.lean
#print axioms StructureCompetition.PencilSelection.Realizes.center
#print axioms StructureCompetition.PencilSelection.IsCenter.twelve
#print axioms StructureCompetition.PencilSelection.IsCenter.high
#print axioms StructureCompetition.PencilSelection.Realizes.analytic_centers

-- Chart.lean
#print axioms StructureCompetition.PencilSelection.Rows.entry_rows
#print axioms StructureCompetition.PencilSelection.read_combine
#print axioms StructureCompetition.PencilSelection.read_fiber
#print axioms StructureCompetition.PencilSelection.model_top
#print axioms StructureCompetition.PencilSelection.model_fiber

-- Coefficients.lean
#print axioms StructureCompetition.PencilSelection.coefficients_injective
#print axioms StructureCompetition.PencilSelection.image_dimension
#print axioms StructureCompetition.PencilSelection.image_order
#print axioms StructureCompetition.PencilSelection.cut_eq
#print axioms StructureCompetition.PencilSelection.six_iff
#print axioms StructureCompetition.PencilSelection.six_dimension
#print axioms StructureCompetition.PencilSelection.marked_starts
#print axioms StructureCompetition.PencilSelection.starts_retains
#print axioms StructureCompetition.PencilSelection.retains_six
#print axioms StructureCompetition.PencilSelection.bounded_plane
#print axioms StructureCompetition.PencilSelection.prefix_dimension
#print axioms StructureCompetition.PencilSelection.plane_dimension
#print axioms StructureCompetition.PencilSelection.codimension_two
#print axioms StructureCompetition.PencilSelection.contains_seven

-- ConeRule.lean
#print axioms StructureCompetition.PencilSelection.coneLift_homogeneous
#print axioms StructureCompetition.PencilSelection.lift_finite
#print axioms StructureCompetition.PencilSelection.lift_vertical
#print axioms StructureCompetition.PencilSelection.homogeneous_rules

-- Coordinates.lean
#print axioms StructureCompetition.PencilSelection.operand_mem
#print axioms StructureCompetition.PencilSelection.operand_decompose
#print axioms StructureCompetition.PencilSelection.L_reduction
#print axioms StructureCompetition.PencilSelection.polar_identity
#print axioms StructureCompetition.PencilSelection.polar_mem
#print axioms StructureCompetition.PencilSelection.rows_single
#print axioms StructureCompetition.PencilSelection.product_rows

-- Crossing.lean
#print axioms StructureCompetition.PencilSelection.persistent_crossing
#print axioms StructureCompetition.PencilSelection.positive_crossing

-- Delete.lean
#print axioms StructureCompetition.PencilSelection.removes_rows
#print axioms StructureCompetition.PencilSelection.Chosen.delete

-- Directional.lean
#print axioms StructureCompetition.PencilSelection.separated_old
#print axioms StructureCompetition.PencilSelection.restore_directions
#print axioms StructureCompetition.PencilSelection.keepsLower_of_selects
#print axioms StructureCompetition.PencilSelection.selected_high
#print axioms StructureCompetition.PencilSelection.selected_six
#print axioms StructureCompetition.PencilSelection.lower_supplies_seven
#print axioms StructureCompetition.PencilSelection.lower_product_output

-- Eliminant.lean
#print axioms StructureCompetition.PencilSelection.eliminate_zero
#print axioms StructureCompetition.PencilSelection.side_zero
#print axioms StructureCompetition.PencilSelection.obstruction_zero
#print axioms StructureCompetition.PencilSelection.center_formula
#print axioms StructureCompetition.PencilSelection.center_positive
#print axioms StructureCompetition.PencilSelection.center_zero

-- EndContinuity.lean
#print axioms StructureCompetition.PencilSelection.wedge_continuous
#print axioms StructureCompetition.PencilSelection.wedge_at
#print axioms StructureCompetition.PencilSelection.fiber_p
#print axioms StructureCompetition.PencilSelection.fiber_b
#print axioms StructureCompetition.PencilSelection.fiber_z
#print axioms StructureCompetition.PencilSelection.fiber_w
#print axioms StructureCompetition.PencilSelection.reverse_p
#print axioms StructureCompetition.PencilSelection.reverse_b
#print axioms StructureCompetition.PencilSelection.other_continuous
#print axioms StructureCompetition.PencilSelection.edge_gap_continuous
#print axioms StructureCompetition.PencilSelection.edge_line_continuous
#print axioms StructureCompetition.PencilSelection.edge_height_continuous
#print axioms StructureCompetition.PencilSelection.end_continuous

-- EndData.lean
#print axioms StructureCompetition.PencilSelection.GoodRoot.other_zero
#print axioms StructureCompetition.PencilSelection.GoodRoot.den_one
#print axioms StructureCompetition.PencilSelection.GoodRoot.rhs
#print axioms StructureCompetition.PencilSelection.GoodRoot.first
#print axioms StructureCompetition.PencilSelection.GoodRoot.last
#print axioms StructureCompetition.PencilSelection.GoodRoot.affine

-- EndExistence.lean
#print axioms StructureCompetition.PencilSelection.affine_crossing
#print axioms StructureCompetition.PencilSelection.GoodRoot.endSlope_ne
#print axioms StructureCompetition.PencilSelection.GoodRoot.endRoot_ne
#print axioms StructureCompetition.PencilSelection.GoodRoot.neighborhood
#print axioms StructureCompetition.PencilSelection.GoodRoot.positive_near

-- EndMatch.lean
#print axioms StructureCompetition.PencilSelection.EndGuard.equal_line
#print axioms StructureCompetition.PencilSelection.EndGuard.equal_height
#print axioms StructureCompetition.PencilSelection.EndGuard.equal_error
#print axioms StructureCompetition.PencilSelection.shifted_mark
#print axioms StructureCompetition.PencilSelection.EndGuard.complete

-- EndScale.lean
#print axioms StructureCompetition.PencilSelection.first_line
#print axioms StructureCompetition.PencilSelection.first_height
#print axioms StructureCompetition.PencilSelection.last_line
#print axioms StructureCompetition.PencilSelection.last_height
#print axioms StructureCompetition.PencilSelection.scaled_lines

-- EndSequence.lean
#print axioms StructureCompetition.PencilSelection.approach_pairs
#print axioms StructureCompetition.PencilSelection.GoodRoot.matching
#print axioms StructureCompetition.PencilSelection.GoodRoot.inverse_limit
#print axioms StructureCompetition.PencilSelection.GoodRoot.far_limit
#print axioms StructureCompetition.PencilSelection.GoodRoot.escape

-- Families.lean
#print axioms StructureCompetition.PencilSelection.starting_limit
#print axioms StructureCompetition.PencilSelection.retained_limit
#print axioms StructureCompetition.PencilSelection.marked_limit
#print axioms StructureCompetition.PencilSelection.starting_distribution
#print axioms StructureCompetition.PencilSelection.retained_distribution
#print axioms StructureCompetition.PencilSelection.marked_distribution

-- Fifth.lean
#print axioms StructureCompetition.PencilSelection.Chosen.wideFit
#print axioms StructureCompetition.PencilSelection.wide_le
#print axioms StructureCompetition.PencilSelection.Valid.wide_size
#print axioms StructureCompetition.PencilSelection.Chosen.wide_eq
#print axioms StructureCompetition.PencilSelection.Chosen.wide_origin
#print axioms StructureCompetition.PencilSelection.fifth_square_limit

-- Finite.lean
#print axioms StructureCompetition.PencilSelection.GoodRoot.near_pair
#print axioms StructureCompetition.PencilSelection.GoodRoot.pairs
#print axioms StructureCompetition.PencilSelection.GoodRoot.preserve
#print axioms StructureCompetition.PencilSelection.finite_shifts
#print axioms StructureCompetition.PencilSelection.directions_of_roots

-- FiniteCover.lean
#print axioms StructureCompetition.PencilSelection.TwoRules.arcs
#print axioms StructureCompetition.PencilSelection.original_mark
#print axioms StructureCompetition.PencilSelection.shifted_leading
#print axioms StructureCompetition.PencilSelection.restored_rules

-- FinitePlan.lean
#print axioms StructureCompetition.PencilSelection.EndGuard.adjust_rows
#print axioms StructureCompetition.PencilSelection.EndGuard.fit
#print axioms StructureCompetition.PencilSelection.EndGuard.analytic
#print axioms StructureCompetition.PencilSelection.GoodRoot.local_plan

-- Fourth.lean
#print axioms StructureCompetition.PencilSelection.Near.partialFit
#print axioms StructureCompetition.PencilSelection.corrected_column
#print axioms StructureCompetition.PencilSelection.Near.fullFit
#print axioms StructureCompetition.PencilSelection.Valid.full_le
#print axioms StructureCompetition.PencilSelection.Near.full_eq
#print axioms StructureCompetition.PencilSelection.Near.square_track
#print axioms StructureCompetition.PencilSelection.fourth_square_limit

-- Gate.lean
#print axioms StructureCompetition.PencilSelection.one_gate
#print axioms StructureCompetition.PencilSelection.gate_product
#print axioms StructureCompetition.PencilSelection.gate_square
#print axioms StructureCompetition.PencilSelection.gate_generated
#print axioms StructureCompetition.PencilSelection.A_outside
#print axioms StructureCompetition.PencilSelection.Chosen.square
#print axioms StructureCompetition.PencilSelection.choose_fifth

-- Grid.lean
#print axioms StructureCompetition.PencilSelection.near_floor
#print axioms StructureCompetition.PencilSelection.parity_distance
#print axioms StructureCompetition.PencilSelection.near_unique
#print axioms StructureCompetition.PencilSelection.near_open
#print axioms StructureCompetition.PencilSelection.uniform_intervals

-- Individual.lean
#print axioms StructureCompetition.PencilSelection.twoTwelves_program
#print axioms StructureCompetition.PencilSelection.individual_low
#print axioms StructureCompetition.PencilSelection.half_C
#print axioms StructureCompetition.PencilSelection.half_mul
#print axioms StructureCompetition.PencilSelection.individual_monic
#print axioms StructureCompetition.PencilSelection.twoTwelves_scale
#print axioms StructureCompetition.PencilSelection.individual
#print axioms StructureCompetition.PencilSelection.plane_square
#print axioms StructureCompetition.PencilSelection.individually_six

-- Isolation.lean
#print axioms StructureCompetition.PencilSelection.power_bound
#print axioms StructureCompetition.PencilSelection.evaluation_bound
#print axioms StructureCompetition.PencilSelection.positive_sextic
#print axioms StructureCompetition.PencilSelection.isolated

-- Line.lean
#print axioms StructureCompetition.PencilSelection.criterion_eval
#print axioms StructureCompetition.PencilSelection.spread_ray
#print axioms StructureCompetition.PencilSelection.Along.criterion_spread
#print axioms StructureCompetition.PencilSelection.Along.vanish
#print axioms StructureCompetition.PencilSelection.Reads.origin_criterion

-- LocalBounds.lean
#print axioms StructureCompetition.PencilSelection.ruleDomain_open
#print axioms StructureCompetition.PencilSelection.ruleDomain_mono
#print axioms StructureCompetition.PencilSelection.local_bound
#print axioms StructureCompetition.PencilSelection.HomogeneousRule.saturated

-- LocalEnd.lean
#print axioms StructureCompetition.PencilSelection.EndGuard.persistence
#print axioms StructureCompetition.PencilSelection.GoodRoot.local_branch

-- LocalTilt.lean
#print axioms StructureCompetition.PencilSelection.GoodInfinity.tilt_branch
#print axioms StructureCompetition.PencilSelection.GoodInfinity.local_tilt

-- Low.lean
#print axioms StructureCompetition.PencilSelection.oneProduct_mono
#print axioms StructureCompetition.PencilSelection.program_extend
#print axioms StructureCompetition.PencilSelection.low_mem
#print axioms StructureCompetition.PencilSelection.low_iff
#print axioms StructureCompetition.PencilSelection.low_bounded
#print axioms StructureCompetition.PencilSelection.high_preserved
#print axioms StructureCompetition.PencilSelection.low_product
#print axioms StructureCompetition.PencilSelection.high_product

-- LowDistinct.lean
#print axioms StructureCompetition.PencilSelection.drop_last
#print axioms StructureCompetition.PencilSelection.early_cubic
#print axioms StructureCompetition.PencilSelection.small_old
#print axioms StructureCompetition.PencilSelection.low_zero
#print axioms StructureCompetition.PencilSelection.correct_zero
#print axioms StructureCompetition.PencilSelection.correct_add

-- Marks.lean
#print axioms StructureCompetition.PencilSelection.twelve_input
#print axioms StructureCompetition.PencilSelection.mark_of_offsets
#print axioms StructureCompetition.PencilSelection.mark_product
#print axioms StructureCompetition.PencilSelection.plane_left
#print axioms StructureCompetition.PencilSelection.plane_right
#print axioms StructureCompetition.PencilSelection.plane_le
#print axioms StructureCompetition.PencilSelection.mem_plane
#print axioms StructureCompetition.PencilSelection.plane_interpolate
#print axioms StructureCompetition.PencilSelection.program_marks
#print axioms StructureCompetition.PencilSelection.program_separated
#print axioms StructureCompetition.PencilSelection.mark_old
#print axioms StructureCompetition.PencilSelection.mark_translate
#print axioms StructureCompetition.PencilSelection.separated_translate

-- Middle.lean
#print axioms StructureCompetition.PencilSelection.Near.lowFit
#print axioms StructureCompetition.PencilSelection.Near.tinyFit
#print axioms StructureCompetition.PencilSelection.Near.middleFit
#print axioms StructureCompetition.PencilSelection.low_le
#print axioms StructureCompetition.PencilSelection.Valid.tiny_le
#print axioms StructureCompetition.PencilSelection.Valid.middle_le
#print axioms StructureCompetition.PencilSelection.Near.tiny_eq
#print axioms StructureCompetition.PencilSelection.Near.middle_eq

-- Midpoint.lean
#print axioms StructureCompetition.PencilSelection.nearby_choice
#print axioms StructureCompetition.PencilSelection.GoodInfinity.midpoints
#print axioms StructureCompetition.PencilSelection.ParallelGuard.adjusted

-- Moving.lean
#print axioms StructureCompetition.PencilSelection.origin_q
#print axioms StructureCompetition.PencilSelection.origin_e
#print axioms StructureCompetition.PencilSelection.origin_u
#print axioms StructureCompetition.PencilSelection.origin_v
#print axioms StructureCompetition.PencilSelection.x_mem_first
#print axioms StructureCompetition.PencilSelection.x2_mem_first
#print axioms StructureCompetition.PencilSelection.origin_valid
#print axioms StructureCompetition.PencilSelection.normal_data
#print axioms StructureCompetition.PencilSelection.Near.quartic
#print axioms StructureCompetition.PencilSelection.Near.track_e
#print axioms StructureCompetition.PencilSelection.Near.track_u
#print axioms StructureCompetition.PencilSelection.Near.track_v
#print axioms StructureCompetition.PencilSelection.square_mono
#print axioms StructureCompetition.PencilSelection.e_u
#print axioms StructureCompetition.PencilSelection.u_v
#print axioms StructureCompetition.PencilSelection.e_v
#print axioms StructureCompetition.PencilSelection.D_one
#print axioms StructureCompetition.PencilSelection.D_X
#print axioms StructureCompetition.PencilSelection.D_S
#print axioms StructureCompetition.PencilSelection.D_Q
#print axioms StructureCompetition.PencilSelection.D_H
#print axioms StructureCompetition.PencilSelection.D_T
#print axioms StructureCompetition.PencilSelection.Valid.u_size
#print axioms StructureCompetition.PencilSelection.Valid.v_size
#print axioms StructureCompetition.PencilSelection.Valid.u_le
#print axioms StructureCompetition.PencilSelection.Valid.v_le

-- Observed.lean
#print axioms StructureCompetition.PencilSelection.combo_exists
#print axioms StructureCompetition.PencilSelection.combo_mem
#print axioms StructureCompetition.PencilSelection.combo_mul
#print axioms StructureCompetition.PencilSelection.Reads.four_zero
#print axioms StructureCompetition.PencilSelection.trace_eq
#print axioms StructureCompetition.PencilSelection.Reads.combo_value
#print axioms StructureCompetition.PencilSelection.Reads.product_trace
#print axioms StructureCompetition.PencilSelection.Reads.vanish

-- OneRule.lean
#print axioms StructureCompetition.PencilSelection.positions_exist
#print axioms StructureCompetition.PencilSelection.bounded_fixed
#print axioms StructureCompetition.PencilSelection.no_single_rule
#print axioms StructureCompetition.PencilSelection.no_compact_rule

-- ParallelData.lean
#print axioms StructureCompetition.PencilSelection.gap_difference
#print axioms StructureCompetition.PencilSelection.line_difference
#print axioms StructureCompetition.PencilSelection.height_difference

-- ParallelEscape.lean
#print axioms StructureCompetition.PencilSelection.QuadraticLimit.mul
#print axioms StructureCompetition.PencilSelection.QuadraticLimit.escape
#print axioms StructureCompetition.PencilSelection.GoodInfinity.quadratic
#print axioms StructureCompetition.PencilSelection.GoodInfinity.escape

-- ParallelLimit.lean
#print axioms StructureCompetition.PencilSelection.offset_zero
#print axioms StructureCompetition.PencilSelection.mean_zero
#print axioms StructureCompetition.PencilSelection.gapD_zero
#print axioms StructureCompetition.PencilSelection.rhs_zero
#print axioms StructureCompetition.PencilSelection.det_zero
#print axioms StructureCompetition.PencilSelection.GoodInfinity.moving_det
#print axioms StructureCompetition.PencilSelection.GoodInfinity.assemble
#print axioms StructureCompetition.PencilSelection.GoodInfinity.middle
#print axioms StructureCompetition.PencilSelection.GoodInfinity.twist
#print axioms StructureCompetition.PencilSelection.GoodInfinity.midSlope_ne
#print axioms StructureCompetition.PencilSelection.GoodInfinity.affine

-- ParallelOpen.lean
#print axioms StructureCompetition.PencilSelection.EntryContinuous.offset
#print axioms StructureCompetition.PencilSelection.EntryContinuous.const
#print axioms StructureCompetition.PencilSelection.mean_cont
#print axioms StructureCompetition.PencilSelection.change_cont
#print axioms StructureCompetition.PencilSelection.plus_cont
#print axioms StructureCompetition.PencilSelection.minus_cont
#print axioms StructureCompetition.PencilSelection.ParallelGuard.gap_cont
#print axioms StructureCompetition.PencilSelection.ParallelGuard.slopes_cont
#print axioms StructureCompetition.PencilSelection.ParallelGuard.last_cont
#print axioms StructureCompetition.PencilSelection.ParallelGuard.open_near
#print axioms StructureCompetition.PencilSelection.GoodInfinity.initial
#print axioms StructureCompetition.PencilSelection.GoodInfinity.solve

-- ParallelRay.lean
#print axioms StructureCompetition.PencilSelection.parallel_formula
#print axioms StructureCompetition.PencilSelection.GoodInfinity.beta_ne
#print axioms StructureCompetition.PencilSelection.GoodInfinity.parallel_nonzero
#print axioms StructureCompetition.PencilSelection.correct_cont
#print axioms StructureCompetition.PencilSelection.EntryContinuous.error
#print axioms StructureCompetition.PencilSelection.GoodInfinity.parallel_cont

-- ParallelScale.lean
#print axioms StructureCompetition.PencilSelection.Entry.scaled_positive
#print axioms StructureCompetition.PencilSelection.Entry.scale_gap
#print axioms StructureCompetition.PencilSelection.Entry.scale_error
#print axioms StructureCompetition.PencilSelection.symmetric_vec
#print axioms StructureCompetition.PencilSelection.plus_scale
#print axioms StructureCompetition.PencilSelection.minus_scale
#print axioms StructureCompetition.PencilSelection.ParallelGuard.same
#print axioms StructureCompetition.PencilSelection.ParallelGuard.complete

-- Partners.lean
#print axioms StructureCompetition.PencilSelection.IsMark.marked
#print axioms StructureCompetition.PencilSelection.IsMark.genuine
#print axioms StructureCompetition.PencilSelection.IsCenter.realize
#print axioms StructureCompetition.PencilSelection.EntryAnalytic.partners

-- Pivots.lean
#print axioms StructureCompetition.PencilSelection.ExactSize.extend
#print axioms StructureCompetition.PencilSelection.ExactSize.eq
#print axioms StructureCompetition.PencilSelection.Pivots.outside
#print axioms StructureCompetition.PencilSelection.Pivots.extend
#print axioms StructureCompetition.PencilSelection.tracked_bot
#print axioms StructureCompetition.PencilSelection.Tracked.extend
#print axioms StructureCompetition.PencilSelection.Tracked.step
#print axioms StructureCompetition.PencilSelection.Tracked.congr
#print axioms StructureCompetition.PencilSelection.Tracked.eq
#print axioms StructureCompetition.PencilSelection.tracked_first

-- Polar.lean
#print axioms StructureCompetition.PencilSelection.solve_polar
#print axioms StructureCompetition.PencilSelection.polar_surjective

-- Position.lean
#print axioms StructureCompetition.PencilSelection.Genuine.head
#print axioms StructureCompetition.PencilSelection.prefix_vanish
#print axioms StructureCompetition.PencilSelection.plane_heads
#print axioms StructureCompetition.PencilSelection.atPositions.flip
#print axioms StructureCompetition.PencilSelection.atPositions.hits
#print axioms StructureCompetition.PencilSelection.marked_position

-- Prefix.lean
#print axioms StructureCompetition.PencilSelection.initial_one
#print axioms StructureCompetition.PencilSelection.initial_X
#print axioms StructureCompetition.PencilSelection.early_one
#print axioms StructureCompetition.PencilSelection.early_X
#print axioms StructureCompetition.PencilSelection.early_X2
#print axioms StructureCompetition.PencilSelection.early_X4
#print axioms StructureCompetition.PencilSelection.mul_C_mem
#print axioms StructureCompetition.PencilSelection.quartic_mem
#print axioms StructureCompetition.PencilSelection.early_le_U
#print axioms StructureCompetition.PencilSelection.U_le_V
#print axioms StructureCompetition.PencilSelection.early_le_V
#print axioms StructureCompetition.PencilSelection.V_le_plane
#print axioms StructureCompetition.PencilSelection.L_mem
#print axioms StructureCompetition.PencilSelection.H_mem
#print axioms StructureCompetition.PencilSelection.T_mem
#print axioms StructureCompetition.PencilSelection.program_first
#print axioms StructureCompetition.PencilSelection.program_early
#print axioms StructureCompetition.PencilSelection.octic_product
#print axioms StructureCompetition.PencilSelection.program_U
#print axioms StructureCompetition.PencilSelection.program_V
#print axioms StructureCompetition.PencilSelection.degree_L
#print axioms StructureCompetition.PencilSelection.degree_H
#print axioms StructureCompetition.PencilSelection.monic_L
#print axioms StructureCompetition.PencilSelection.monic_H
#print axioms StructureCompetition.PencilSelection.monic_T
#print axioms StructureCompetition.PencilSelection.degree_T
#print axioms StructureCompetition.PencilSelection.bounded_U
#print axioms StructureCompetition.PencilSelection.bounded_V
#print axioms StructureCompetition.PencilSelection.above_bound
#print axioms StructureCompetition.PencilSelection.rank_early
#print axioms StructureCompetition.PencilSelection.rank_U
#print axioms StructureCompetition.PencilSelection.rank_V
#print axioms StructureCompetition.PencilSelection.rank_plane

-- Prescription.lean
#print axioms StructureCompetition.PencilSelection.AnalyticPlan.comp
#print axioms StructureCompetition.PencilSelection.Fit.scale
#print axioms StructureCompetition.PencilSelection.Fit.finite
#print axioms StructureCompetition.PencilSelection.Fit.reciprocal

-- Program.lean
#print axioms StructureCompetition.PencilSelection.old_mem
#print axioms StructureCompetition.PencilSelection.new_mem
#print axioms StructureCompetition.PencilSelection.augment_le
#print axioms StructureCompetition.PencilSelection.mem_augment
#print axioms StructureCompetition.PencilSelection.augment_eq
#print axioms StructureCompetition.PencilSelection.compose_program
#print axioms StructureCompetition.PencilSelection.program_contains
#print axioms StructureCompetition.PencilSelection.program_pad
#print axioms StructureCompetition.PencilSelection.program_finite
#print axioms StructureCompetition.PencilSelection.rank_augment
#print axioms StructureCompetition.PencilSelection.rank_augment_le
#print axioms StructureCompetition.PencilSelection.program_rank
#print axioms StructureCompetition.PencilSelection.bounded_augment
#print axioms StructureCompetition.PencilSelection.bounded_mono
#print axioms StructureCompetition.PencilSelection.bounded_constant
#print axioms StructureCompetition.PencilSelection.bounded_initial
#print axioms StructureCompetition.PencilSelection.rank_initial
#print axioms StructureCompetition.PencilSelection.program_degree
#print axioms StructureCompetition.PencilSelection.program_dimension

-- Rank.lean
#print axioms StructureCompetition.PencilSelection.Sized.subset
#print axioms StructureCompetition.PencilSelection.Sized.addColumn
#print axioms StructureCompetition.PencilSelection.mixed_mem
#print axioms StructureCompetition.PencilSelection.square_augment_le
#print axioms StructureCompetition.PencilSelection.square_size
#print axioms StructureCompetition.PencilSelection.square_step
#print axioms StructureCompetition.PencilSelection.first_size
#print axioms StructureCompetition.PencilSelection.first_square_size
#print axioms StructureCompetition.PencilSelection.tilted_square
#print axioms StructureCompetition.PencilSelection.drift_size
#print axioms StructureCompetition.PencilSelection.drift_square_size

-- Ray.lean
#print axioms StructureCompetition.PencilSelection.GoodRoot.weight_ne
#print axioms StructureCompetition.PencilSelection.GoodRoot.beta_ne
#print axioms StructureCompetition.PencilSelection.ray_mem
#print axioms StructureCompetition.PencilSelection.GoodRoot.ray_not_old
#print axioms StructureCompetition.PencilSelection.low_ray_identity
#print axioms StructureCompetition.PencilSelection.ray_modulo
#print axioms StructureCompetition.PencilSelection.independent_rays

-- RayLimit.lean
#print axioms StructureCompetition.PencilSelection.limit_correct
#print axioms StructureCompetition.PencilSelection.GoodRoot.first_limit
#print axioms StructureCompetition.PencilSelection.GoodRoot.ray_limit

-- Readings.lean
#print axioms StructureCompetition.PencilSelection.Near.readers
#print axioms StructureCompetition.PencilSelection.Reads.old
#print axioms StructureCompetition.PencilSelection.Reads.cols
#print axioms StructureCompetition.PencilSelection.Reads.early_zero
#print axioms StructureCompetition.PencilSelection.Reads.middle_zero
#print axioms StructureCompetition.PencilSelection.Reads.quartic_square
#print axioms StructureCompetition.PencilSelection.Reads.cross

-- Readout.lean
#print axioms StructureCompetition.PencilSelection.target_inclusion
#print axioms StructureCompetition.PencilSelection.target_rank
#print axioms StructureCompetition.PencilSelection.target_codimension
#print axioms StructureCompetition.PencilSelection.through_start
#print axioms StructureCompetition.PencilSelection.through_marked
#print axioms StructureCompetition.PencilSelection.through_larger
#print axioms StructureCompetition.PencilSelection.through_retained
#print axioms StructureCompetition.PencilSelection.through_all
#print axioms StructureCompetition.PencilSelection.adaptive_six
#print axioms StructureCompetition.PencilSelection.six_upper
#print axioms StructureCompetition.PencilSelection.seven_contains
#print axioms StructureCompetition.PencilSelection.zero_seven
#print axioms StructureCompetition.PencilSelection.six_closure_dimension
#print axioms StructureCompetition.PencilSelection.six_zero_iff
#print axioms StructureCompetition.PencilSelection.six_positive
#print axioms StructureCompetition.PencilSelection.strict_penalty
#print axioms StructureCompetition.PencilSelection.all_norms

-- Realization.lean
#print axioms StructureCompetition.PencilSelection.head_refine
#print axioms StructureCompetition.PencilSelection.head_cross
#print axioms StructureCompetition.PencilSelection.model_realizes
#print axioms StructureCompetition.PencilSelection.chart_exists

-- Reciprocal.lean
#print axioms StructureCompetition.PencilSelection.reverse_at_zero
#print axioms StructureCompetition.PencilSelection.reverse_tail
#print axioms StructureCompetition.PencilSelection.reverse_gap
#print axioms StructureCompetition.PencilSelection.displacement_mul
#print axioms StructureCompetition.PencilSelection.reverse_line
#print axioms StructureCompetition.PencilSelection.reverse_height
#print axioms StructureCompetition.PencilSelection.reverse_eval
#print axioms StructureCompetition.PencilSelection.reverse_positive
#print axioms StructureCompetition.PencilSelection.gap_scale
#print axioms StructureCompetition.PencilSelection.reverse_line_scale
#print axioms StructureCompetition.PencilSelection.reverse_height_scale

-- Repair.lean
#print axioms StructureCompetition.PencilSelection.input_polar
#print axioms StructureCompetition.PencilSelection.four_low
#print axioms StructureCompetition.PencilSelection.discrepancy
#print axioms StructureCompetition.PencilSelection.difference_square
#print axioms StructureCompetition.PencilSelection.four_remove
#print axioms StructureCompetition.PencilSelection.repaired

-- RowTable.lean
#print axioms StructureCompetition.PencilSelection.Table.push_space
#print axioms StructureCompetition.PencilSelection.Table.base_le
#print axioms StructureCompetition.PencilSelection.Table.col_mem
#print axioms StructureCompetition.PencilSelection.adjust_apply
#print axioms StructureCompetition.PencilSelection.Table.reads.push
#print axioms StructureCompetition.PencilSelection.fitted_base
#print axioms StructureCompetition.PencilSelection.Fitted.push
#print axioms StructureCompetition.PencilSelection.Fitted.step

-- Selection.lean
#print axioms StructureCompetition.PencilSelection.Fit.realize
#print axioms StructureCompetition.PencilSelection.AnalyticPlan.realize
#print axioms StructureCompetition.PencilSelection.local_selections

-- SelectionGerm.lean
#print axioms StructureCompetition.PencilSelection.AnalyticRows.congr
#print axioms StructureCompetition.PencilSelection.AnalyticSelection.congr
#print axioms StructureCompetition.PencilSelection.AnalyticSelection.comp
#print axioms StructureCompetition.PencilSelection.SelectsAt.scale
#print axioms StructureCompetition.PencilSelection.SelectsAt.finite
#print axioms StructureCompetition.PencilSelection.SelectsAt.reciprocal
#print axioms StructureCompetition.PencilSelection.GoodNear.congr

-- SelectionWeights.lean
#print axioms StructureCompetition.PencilSelection.SelectsAt.interpolate
#print axioms StructureCompetition.PencilSelection.SelectsAt.data_degree
#print axioms StructureCompetition.PencilSelection.AnalyticSelection.weights
#print axioms StructureCompetition.PencilSelection.AnalyticSelection.data

-- Sequence.lean
#print axioms StructureCompetition.PencilSelection.limit_const
#print axioms StructureCompetition.PencilSelection.CoeffLimit.congr
#print axioms StructureCompetition.PencilSelection.CoeffLimit.unique
#print axioms StructureCompetition.PencilSelection.CoeffLimit.eventually_ne
#print axioms StructureCompetition.PencilSelection.CoeffLimit.comp
#print axioms StructureCompetition.PencilSelection.CoeffLimit.add
#print axioms StructureCompetition.PencilSelection.CoeffLimit.sub
#print axioms StructureCompetition.PencilSelection.CoeffLimit.neg
#print axioms StructureCompetition.PencilSelection.CoeffLimit.mul
#print axioms StructureCompetition.PencilSelection.CoeffLimit.smul
#print axioms StructureCompetition.PencilSelection.CoeffLimit.C_mul
#print axioms StructureCompetition.PencilSelection.limit_C
#print axioms StructureCompetition.PencilSelection.limit_tilted

-- ShiftRoot.lean
#print axioms StructureCompetition.PencilSelection.shift_reciprocal
#print axioms StructureCompetition.PencilSelection.GoodRoot.shift
#print axioms StructureCompetition.PencilSelection.wedge_first_smul
#print axioms StructureCompetition.PencilSelection.GoodRoot.shift_det
#print axioms StructureCompetition.PencilSelection.GoodRoot.shift_values

-- ShiftSelection.lean
#print axioms StructureCompetition.PencilSelection.shiftDirection_ne
#print axioms StructureCompetition.PencilSelection.shiftDirection_analytic
#print axioms StructureCompetition.PencilSelection.IsMark.shift
#print axioms StructureCompetition.PencilSelection.SelectsAt.shift
#print axioms StructureCompetition.PencilSelection.HomogeneousRule.shift
#print axioms StructureCompetition.PencilSelection.GoodNear.shift
#print axioms StructureCompetition.PencilSelection.shifted_two_rules

-- Simultaneous.lean
#print axioms StructureCompetition.PencilSelection.symmetric_mark
#print axioms StructureCompetition.PencilSelection.symmetric_pair
#print axioms StructureCompetition.PencilSelection.corrected_plane
#print axioms StructureCompetition.PencilSelection.simultaneously_three
#print axioms StructureCompetition.PencilSelection.simultaneously_seven

-- Sixth.lean
#print axioms StructureCompetition.PencilSelection.Removes.keeps_old
#print axioms StructureCompetition.PencilSelection.Removes.reduces
#print axioms StructureCompetition.PencilSelection.Removes.project_product
#print axioms StructureCompetition.PencilSelection.sixth_impossible

-- Spread.lean
#print axioms StructureCompetition.PencilSelection.spread_C
#print axioms StructureCompetition.PencilSelection.spread_const
#print axioms StructureCompetition.PencilSelection.Spread.add
#print axioms StructureCompetition.PencilSelection.Spread.sub
#print axioms StructureCompetition.PencilSelection.Spread.neg
#print axioms StructureCompetition.PencilSelection.Spread.mul
#print axioms StructureCompetition.PencilSelection.Spread.sq
#print axioms StructureCompetition.PencilSelection.spread_side
#print axioms StructureCompetition.PencilSelection.spread_eliminate

-- Square.lean
#print axioms StructureCompetition.PencilSelection.square_bound
#print axioms StructureCompetition.PencilSelection.within_square
#print axioms StructureCompetition.PencilSelection.U_square_rows
#print axioms StructureCompetition.PencilSelection.U_square_single
#print axioms StructureCompetition.PencilSelection.V_le_U_square
#print axioms StructureCompetition.PencilSelection.V_le_V_square
#print axioms StructureCompetition.PencilSelection.U_square_le_V_square
#print axioms StructureCompetition.PencilSelection.V_square_decompose
#print axioms StructureCompetition.PencilSelection.V_square_head
#print axioms StructureCompetition.PencilSelection.head_24
#print axioms StructureCompetition.PencilSelection.head_below_24

-- Stability.lean
#print axioms StructureCompetition.PencilSelection.dualRow_apply
#print axioms StructureCompetition.PencilSelection.dualRow_works
#print axioms StructureCompetition.PencilSelection.DualTo.notMem
#print axioms StructureCompetition.PencilSelection.DualTo.remove
#print axioms StructureCompetition.PencilSelection.Projects.next
#print axioms StructureCompetition.PencilSelection.stable_bot
#print axioms StructureCompetition.PencilSelection.Stable.congr
#print axioms StructureCompetition.PencilSelection.Stable.closed
#print axioms StructureCompetition.PencilSelection.Stable.approach
#print axioms StructureCompetition.PencilSelection.Stable.dual
#print axioms StructureCompetition.PencilSelection.Stable.fresh
#print axioms StructureCompetition.PencilSelection.Stable.extend

-- Tilt.lean
#print axioms StructureCompetition.PencilSelection.tilted_plus
#print axioms StructureCompetition.PencilSelection.tilted_minus
#print axioms StructureCompetition.PencilSelection.Entry.scale_twice
#print axioms StructureCompetition.PencilSelection.leftE_fiber
#print axioms StructureCompetition.PencilSelection.rightE_fiber
#print axioms StructureCompetition.PencilSelection.untilted

-- TiltPlan.lean
#print axioms StructureCompetition.PencilSelection.TiltGuard.positive
#print axioms StructureCompetition.PencilSelection.TiltGuard.conditions
#print axioms StructureCompetition.PencilSelection.TiltGuard.fit
#print axioms StructureCompetition.PencilSelection.TiltGuard.analytic_plan
#print axioms StructureCompetition.PencilSelection.GoodInfinity.local_plan

-- TiltSystem.lean
#print axioms StructureCompetition.PencilSelection.GoodInfinity.tilt_initial
#print axioms StructureCompetition.PencilSelection.GoodInfinity.tilt_affine
#print axioms StructureCompetition.PencilSelection.TiltGuard.same
#print axioms StructureCompetition.PencilSelection.TiltGuard.divisors

-- TwoRules.lean
#print axioms StructureCompetition.PencilSelection.direction_bound
#print axioms StructureCompetition.PencilSelection.one_position_impossible
#print axioms StructureCompetition.PencilSelection.exactly_two_rules

-- Unique.lean
#print axioms StructureCompetition.PencilSelection.Reads.pivot_zero
#print axioms StructureCompetition.PencilSelection.scale_product
#print axioms StructureCompetition.PencilSelection.fifth_subset
#print axioms StructureCompetition.PencilSelection.Chosen.no_second

-- Vectors.lean
#print axioms StructureCompetition.PencilSelection.solve_pair
#print axioms StructureCompetition.PencilSelection.left_pair
#print axioms StructureCompetition.PencilSelection.right_pair
#print axioms StructureCompetition.PencilSelection.correct_mem
#print axioms StructureCompetition.PencilSelection.correct_scale
#print axioms StructureCompetition.PencilSelection.error_mem
#print axioms StructureCompetition.PencilSelection.error_formula
