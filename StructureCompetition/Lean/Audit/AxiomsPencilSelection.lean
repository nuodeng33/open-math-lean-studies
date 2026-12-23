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

-- AlignedRows.lean
#print axioms StructureCompetition.PencilSelection.aligned_iff
#print axioms StructureCompetition.PencilSelection.low_aligned
#print axioms StructureCompetition.PencilSelection.aligned_lower
#print axioms StructureCompetition.PencilSelection.aligned_bound
#print axioms StructureCompetition.PencilSelection.aligned_mono
#print axioms StructureCompetition.PencilSelection.reverse_product
#print axioms StructureCompetition.PencilSelection.second_row
#print axioms StructureCompetition.PencilSelection.aligned_mul
#print axioms StructureCompetition.PencilSelection.aligned_square

-- AlignedStrip.lean
#print axioms StructureCompetition.PencilSelection.aligned_strip_of
#print axioms StructureCompetition.PencilSelection.FastFour.square_twelve
#print axioms StructureCompetition.PencilSelection.FastFour.aligned_sixteen
#print axioms StructureCompetition.PencilSelection.FastFour.aligned_twenty
#print axioms StructureCompetition.PencilSelection.FastFour.sixteen_output

-- AllDirections.lean
#print axioms StructureCompetition.PencilSelection.GoodInfinity.all_large
#print axioms StructureCompetition.PencilSelection.GoodInfinity.preserve
#print axioms StructureCompetition.PencilSelection.projective_selection
#print axioms StructureCompetition.PencilSelection.all_real_directions
#print axioms StructureCompetition.PencilSelection.preserving_the_pencil

-- AllTargets.lean
#print axioms StructureCompetition.PencilSelection.chosen_first_identity
#print axioms StructureCompetition.PencilSelection.TailData.offset
#print axioms StructureCompetition.PencilSelection.TailData.ends
#print axioms StructureCompetition.PencilSelection.TailData.all_directions
#print axioms StructureCompetition.PencilSelection.TailData.two_rules
#print axioms StructureCompetition.PencilSelection.all_target_selection
#print axioms StructureCompetition.PencilSelection.one_pair_every_direction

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

-- BasisExistence.lean
#print axioms StructureCompetition.PencilSelection.Prefix.reduced
#print axioms StructureCompetition.PencilSelection.aligned_normalize
#print axioms StructureCompetition.PencilSelection.FastFour.reduced
#print axioms StructureCompetition.PencilSelection.FastFour.one
#print axioms StructureCompetition.PencilSelection.SixPair.direct_square
#print axioms StructureCompetition.PencilSelection.SixPair.twelve_basis

-- BasisRecovery.lean
#print axioms StructureCompetition.PencilSelection.aligned_remainder
#print axioms StructureCompetition.PencilSelection.ReducedBasis.read_ten
#print axioms StructureCompetition.PencilSelection.ReducedBasis.octic_eq
#print axioms StructureCompetition.PencilSelection.ReducedBasis.twelve_eq
#print axioms StructureCompetition.PencilSelection.ReducedBasis.recover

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

-- CenteredPair.lean
#print axioms StructureCompetition.PencilSelection.octic_aligned
#print axioms StructureCompetition.PencilSelection.quartic_aligned
#print axioms StructureCompetition.PencilSelection.prefix_aligned
#print axioms StructureCompetition.PencilSelection.square_centered
#print axioms StructureCompetition.PencilSelection.JointLimit.centered
#print axioms StructureCompetition.PencilSelection.centered_iff
#print axioms StructureCompetition.PencilSelection.positive_pair_of_centered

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

-- ChartAlmostEverywhere.lean
#print axioms StructureCompetition.PencilSelection.semi_guarded_image
#print axioms StructureCompetition.PencilSelection.semi_guarded_targets
#print axioms StructureCompetition.PencilSelection.chart_zero_ae
#print axioms StructureCompetition.PencilSelection.chart_price_iff
#print axioms StructureCompetition.PencilSelection.chart_residual_price
#print axioms StructureCompetition.PencilSelection.chart_single_price

-- ChartCase.lean
#print axioms StructureCompetition.PencilSelection.high_separated
#print axioms StructureCompetition.PencilSelection.SixPair.chart
#print axioms StructureCompetition.PencilSelection.OrdinaryPair.chart

-- ChartEstimate.lean
#print axioms StructureCompetition.PencilSelection.guarded_origin
#print axioms StructureCompetition.PencilSelection.guarded_in_targets
#print axioms StructureCompetition.PencilSelection.guarded_target_nonempty
#print axioms StructureCompetition.PencilSelection.full_distance
#print axioms StructureCompetition.PencilSelection.guarded_distance
#print axioms StructureCompetition.PencilSelection.full_cone
#print axioms StructureCompetition.PencilSelection.seven_test
#print axioms StructureCompetition.PencilSelection.chart_bound
#print axioms StructureCompetition.PencilSelection.chart_linear

-- ChartMarks.lean
#print axioms StructureCompetition.PencilSelection.monicAt_row
#print axioms StructureCompetition.PencilSelection.monicAt_split
#print axioms StructureCompetition.PencilSelection.high_product_mark
#print axioms StructureCompetition.PencilSelection.leading_steps
#print axioms StructureCompetition.PencilSelection.low_product_mark

-- ChartParameters.lean
#print axioms StructureCompetition.PencilSelection.fourSlots_mem
#print axioms StructureCompetition.PencilSelection.oldSlots_mem
#print axioms StructureCompetition.PencilSelection.oldSlots_exhaust
#print axioms StructureCompetition.PencilSelection.parameters_polar

-- ChartPath.lean
#print axioms StructureCompetition.PencilSelection.gap_path
#print axioms StructureCompetition.PencilSelection.mark_path_rows
#print axioms StructureCompetition.PencilSelection.chart_path

-- ChartPrefix.lean
#print axioms StructureCompetition.PencilSelection.prefixFrom_H
#print axioms StructureCompetition.PencilSelection.prefixFrom_L
#print axioms StructureCompetition.PencilSelection.prefixFrom_space
#print axioms StructureCompetition.PencilSelection.FastFour.prefix_of_product
#print axioms StructureCompetition.PencilSelection.FastFour.as_prefix

-- ChartSphere.lean
#print axioms StructureCompetition.PencilSelection.guarded_smul
#print axioms StructureCompetition.PencilSelection.guarded_subspace
#print axioms StructureCompetition.PencilSelection.angle_covered
#print axioms StructureCompetition.PencilSelection.chart_dense_iff
#print axioms StructureCompetition.PencilSelection.price_zero_on_guarded

-- CheckedChart.lean
#print axioms StructureCompetition.PencilSelection.checkedChart_val
#print axioms StructureCompetition.PencilSelection.CheckedChart.p_val
#print axioms StructureCompetition.PencilSelection.CheckedChart.det_val
#print axioms StructureCompetition.PencilSelection.CheckedChart.mass_val
#print axioms StructureCompetition.PencilSelection.CheckedChart.alpha_val
#print axioms StructureCompetition.PencilSelection.CheckedChart.nu_val
#print axioms StructureCompetition.PencilSelection.CheckedChart.last_val

-- CheckedFrame.lean
#print axioms StructureCompetition.PencilSelection.checkedOperand_val
#print axioms StructureCompetition.PencilSelection.CheckedQuad.plus_val
#print axioms StructureCompetition.PencilSelection.checkedPolar_val
#print axioms StructureCompetition.PencilSelection.CheckedRows.combine_val
#print axioms StructureCompetition.PencilSelection.checkedCross_val
#print axioms StructureCompetition.PencilSelection.checkedLowerRows_val

-- CheckedMinor.lean
#print axioms StructureCompetition.PencilSelection.CheckedOdd.divide_val
#print axioms StructureCompetition.PencilSelection.CheckedOdd.residue_val
#print axioms StructureCompetition.PencilSelection.CheckedOdd.slope_val
#print axioms StructureCompetition.PencilSelection.checkedMinor_val

-- CheckedPrefix.lean
#print axioms StructureCompetition.PencilSelection.slot_seed
#print axioms StructureCompetition.PencilSelection.slot_in_range
#print axioms StructureCompetition.PencilSelection.checkedPrefix_val
#print axioms StructureCompetition.PencilSelection.CheckedPrefix.read_u
#print axioms StructureCompetition.PencilSelection.CheckedPrefix.read_v
#print axioms StructureCompetition.PencilSelection.CheckedPrefix.read_h
#print axioms StructureCompetition.PencilSelection.checked_negative

-- CheckedReadings.lean
#print axioms StructureCompetition.PencilSelection.real_head
#print axioms StructureCompetition.PencilSelection.real_low
#print axioms StructureCompetition.PencilSelection.real_line
#print axioms StructureCompetition.PencilSelection.real_side
#print axioms StructureCompetition.PencilSelection.real_last

-- CheckedScalar.lean
#print axioms StructureCompetition.PencilSelection.CheckedScalar.pos
#print axioms StructureCompetition.PencilSelection.CheckedScalar.neg
#print axioms StructureCompetition.PencilSelection.CheckedScalar.ne

-- CheckedSeries.lean
#print axioms StructureCompetition.PencilSelection.checkedSeries_val
#print axioms StructureCompetition.PencilSelection.checkedLaurent_val
#print axioms StructureCompetition.PencilSelection.checkedPaired_val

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

-- ColumnStep.lean
#print axioms StructureCompetition.PencilSelection.different_degrees
#print axioms StructureCompetition.PencilSelection.GateRows.adjoin_column
#print axioms StructureCompetition.PencilSelection.GateRows.new_column

-- ConeEstimate.lean
#print axioms StructureCompetition.PencilSelection.cone_estimate
#print axioms StructureCompetition.PencilSelection.embedded_distance

-- ConeGap.lean
#print axioms StructureCompetition.PencilSelection.ConeFit.rescale
#print axioms StructureCompetition.PencilSelection.AvoidsTest.gap
#print axioms StructureCompetition.PencilSelection.ConeFit.compare

-- ConeRule.lean
#print axioms StructureCompetition.PencilSelection.coneLift_homogeneous
#print axioms StructureCompetition.PencilSelection.lift_finite
#print axioms StructureCompetition.PencilSelection.lift_vertical
#print axioms StructureCompetition.PencilSelection.homogeneous_rules

-- ConicMeasure.lean
#print axioms StructureCompetition.PencilSelection.interior_guarded
#print axioms StructureCompetition.PencilSelection.conull_guarded_sphere
#print axioms StructureCompetition.PencilSelection.chart_zero_price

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

-- DenseSigns.lean
#print axioms StructureCompetition.PencilSelection.polynomial_ae_sign
#print axioms StructureCompetition.PencilSelection.semi_ae_constant
#print axioms StructureCompetition.PencilSelection.semi_dense_interior

-- Dilation.lean
#print axioms StructureCompetition.PencilSelection.dilate_add
#print axioms StructureCompetition.PencilSelection.dilate_mul
#print axioms StructureCompetition.PencilSelection.dilate_coeff_raw
#print axioms StructureCompetition.PencilSelection.dilate_coeff
#print axioms StructureCompetition.PencilSelection.dilate_degree
#print axioms StructureCompetition.PencilSelection.dilate_roots
#print axioms StructureCompetition.PencilSelection.dilate_offset
#print axioms StructureCompetition.PencilSelection.dilate_monomial
#print axioms StructureCompetition.PencilSelection.dilate_pow

-- DirectGuard.lean
#print axioms StructureCompetition.PencilSelection.SixteenModel.direct_zero
#print axioms StructureCompetition.PencilSelection.SixPair.direct_zero
#print axioms StructureCompetition.PencilSelection.CoeffLimit.chi

-- Directional.lean
#print axioms StructureCompetition.PencilSelection.separated_old
#print axioms StructureCompetition.PencilSelection.restore_directions
#print axioms StructureCompetition.PencilSelection.keepsLower_of_selects
#print axioms StructureCompetition.PencilSelection.selected_high
#print axioms StructureCompetition.PencilSelection.selected_six
#print axioms StructureCompetition.PencilSelection.lower_supplies_seven
#print axioms StructureCompetition.PencilSelection.lower_product_output

-- DistanceComparison.lean
#print axioms StructureCompetition.PencilSelection.ComparisonCost.joint
#print axioms StructureCompetition.PencilSelection.RawPencil.comparison
#print axioms StructureCompetition.PencilSelection.RawPencil.all_seven
#print axioms StructureCompetition.PencilSelection.RawPencil.zero_transfer
#print axioms StructureCompetition.PencilSelection.comparison_compact

-- DistinctReadings.lean
#print axioms StructureCompetition.PencilSelection.readingMatrix_eq
#print axioms StructureCompetition.PencilSelection.DistinctReadings.finite

-- DyadicJet.lean

-- DyadicRounding.lean
#print axioms StructureCompetition.PencilSelection.rounded_integer
#print axioms StructureCompetition.PencilSelection.rounded_radius
#print axioms StructureCompetition.PencilSelection.rounded_ball
#print axioms StructureCompetition.PencilSelection.midpoint_mul
#print axioms StructureCompetition.PencilSelection.midpoint_inverse

-- EarlyRows.lean
#print axioms StructureCompetition.PencilSelection.monicAt_span
#print axioms StructureCompetition.PencilSelection.first_of_degree
#print axioms StructureCompetition.PencilSelection.aligned_one
#print axioms StructureCompetition.PencilSelection.FastFour.first_eq
#print axioms StructureCompetition.PencilSelection.FastFour.second_eq

-- ElevenRows.lean
#print axioms StructureCompetition.PencilSelection.AlongPrefix.observers
#print axioms StructureCompetition.PencilSelection.Scans.old
#print axioms StructureCompetition.PencilSelection.Scans.cols

-- Eliminant.lean
#print axioms StructureCompetition.PencilSelection.eliminate_zero
#print axioms StructureCompetition.PencilSelection.side_zero
#print axioms StructureCompetition.PencilSelection.obstruction_zero
#print axioms StructureCompetition.PencilSelection.center_formula
#print axioms StructureCompetition.PencilSelection.center_positive
#print axioms StructureCompetition.PencilSelection.center_zero

-- Enclosure.lean
#print axioms StructureCompetition.PencilSelection.Enclosure.holds.add
#print axioms StructureCompetition.PencilSelection.Enclosure.holds.neg
#print axioms StructureCompetition.PencilSelection.Enclosure.holds.mul
#print axioms StructureCompetition.PencilSelection.Enclosure.holds.inv
#print axioms StructureCompetition.PencilSelection.Enclosure.holds.pos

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

-- ExceptionalSeeds.lean
#print axioms StructureCompetition.PencilSelection.semi_seed_ball
#print axioms StructureCompetition.PencilSelection.seedMap_poly
#print axioms StructureCompetition.PencilSelection.semi_exceptionalSeeds
#print axioms StructureCompetition.PencilSelection.exceptionalSeeds_thin
#print axioms StructureCompetition.PencilSelection.first_target_exception

-- FactorChecks.lean
#print axioms StructureCompetition.PencilSelection.checkedChi_val
#print axioms StructureCompetition.PencilSelection.factor_checked
#print axioms StructureCompetition.PencilSelection.seed_guards

-- FactorGraph.lean
#print axioms StructureCompetition.PencilSelection.semi_comparison_cost
#print axioms StructureCompetition.PencilSelection.price_iff
#print axioms StructureCompetition.PencilSelection.smap_comparison_price
#print axioms StructureCompetition.PencilSelection.smap_comparison_factor
#print axioms StructureCompetition.PencilSelection.semi_guarded
#print axioms StructureCompetition.PencilSelection.simultaneous_comparison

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

-- FifthGap.lean
#print axioms StructureCompetition.PencilSelection.low_aligned_const
#print axioms StructureCompetition.PencilSelection.GateRows.repeated_sixteen
#print axioms StructureCompetition.PencilSelection.GateRows.twelve_gap
#print axioms StructureCompetition.PencilSelection.GateRows.third_octic

-- FifthLimit.lean
#print axioms StructureCompetition.PencilSelection.IsolatedPair.limit_line
#print axioms StructureCompetition.PencilSelection.IsolatedPair.limit_product
#print axioms StructureCompetition.PencilSelection.IsolatedPair.fifth_subset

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

-- FirstDot.lean
#print axioms StructureCompetition.PencilSelection.firstTestRow_spec
#print axioms StructureCompetition.PencilSelection.FirstChecked.difference
#print axioms StructureCompetition.PencilSelection.FirstChecked.error

-- FirstException.lean
#print axioms StructureCompetition.PencilSelection.first_exception

-- FirstMatrix.lean
#print axioms StructureCompetition.PencilSelection.firstRowValue_coeffs
#print axioms StructureCompetition.PencilSelection.firstRow_models
#print axioms StructureCompetition.PencilSelection.checkFirstRow_spec
#print axioms StructureCompetition.PencilSelection.first_certified

-- FirstSection.lean
#print axioms StructureCompetition.PencilSelection.seed_first_monic
#print axioms StructureCompetition.PencilSelection.normalized_five
#print axioms StructureCompetition.PencilSelection.restore_five
#print axioms StructureCompetition.PencilSelection.firstMap_poly
#print axioms StructureCompetition.PencilSelection.first_five_poly

-- FirstSlots.lean
#print axioms StructureCompetition.PencilSelection.firstSlot_injective
#print axioms StructureCompetition.PencilSelection.firstEmbed_on
#print axioms StructureCompetition.PencilSelection.firstEmbed_off
#print axioms StructureCompetition.PencilSelection.firstEmbed_bound
#print axioms StructureCompetition.PencilSelection.firstSlice_sub
#print axioms StructureCompetition.PencilSelection.firstSlice_mem
#print axioms StructureCompetition.PencilSelection.dominant_of_error

-- FirstWeights.lean
#print axioms StructureCompetition.PencilSelection.minorSeed_good
#print axioms StructureCompetition.PencilSelection.minor_valid
#print axioms StructureCompetition.PencilSelection.first_dominant

-- FiveFilter.lean
#print axioms StructureCompetition.PencilSelection.five_checked
#print axioms StructureCompetition.PencilSelection.Move.five
#print axioms StructureCompetition.PencilSelection.GateHistory.five_filter
#print axioms StructureCompetition.PencilSelection.GateHistory.five_cost

-- FiveImage.lean
#print axioms StructureCompetition.PencilSelection.five_entry_rows
#print axioms StructureCompetition.PencilSelection.five_image_iff
#print axioms StructureCompetition.PencilSelection.five_entry_poly
#print axioms StructureCompetition.PencilSelection.semi_fiveImage
#print axioms StructureCompetition.PencilSelection.five_thin
#print axioms StructureCompetition.PencilSelection.five_polynomial

-- FiveNormal.lean
#print axioms StructureCompetition.PencilSelection.centered24.ext
#print axioms StructureCompetition.PencilSelection.five_rows_surjective
#print axioms StructureCompetition.PencilSelection.normalFive_continuous
#print axioms StructureCompetition.PencilSelection.normalFive_rows
#print axioms StructureCompetition.PencilSelection.centered24.normal

-- FiveParameters.lean
#print axioms StructureCompetition.PencilSelection.known_size
#print axioms StructureCompetition.PencilSelection.five_dependent
#print axioms StructureCompetition.PencilSelection.five_independent

-- FiveTail.lean
#print axioms StructureCompetition.PencilSelection.restore_tail
#print axioms StructureCompetition.PencilSelection.scaledData_poly
#print axioms StructureCompetition.PencilSelection.TailData.seed_value
#print axioms StructureCompetition.PencilSelection.TailData.seed_five
#print axioms StructureCompetition.PencilSelection.restricted_finite
#print axioms StructureCompetition.PencilSelection.five_exceptions_finite
#print axioms StructureCompetition.PencilSelection.exclude_five_tail

-- FiveTransform.lean
#print axioms StructureCompetition.PencilSelection.polynomial_array
#print axioms StructureCompetition.PencilSelection.changeFive_rows
#print axioms StructureCompetition.PencilSelection.scaleFive_rows
#print axioms StructureCompetition.PencilSelection.changeFive_poly
#print axioms StructureCompetition.PencilSelection.changeFive_closed
#print axioms StructureCompetition.PencilSelection.scaleFive_closed

-- Fourth.lean
#print axioms StructureCompetition.PencilSelection.Near.partialFit
#print axioms StructureCompetition.PencilSelection.corrected_column
#print axioms StructureCompetition.PencilSelection.Near.fullFit
#print axioms StructureCompetition.PencilSelection.Valid.full_le
#print axioms StructureCompetition.PencilSelection.Near.full_eq
#print axioms StructureCompetition.PencilSelection.Near.square_track
#print axioms StructureCompetition.PencilSelection.fourth_square_limit

-- FunctionGraphs.lean
#print axioms StructureCompetition.PencilSelection.SMap.test
#print axioms StructureCompetition.PencilSelection.SMap.preimage
#print axioms StructureCompetition.PencilSelection.SMap.pull
#print axioms StructureCompetition.PencilSelection.SMap.comp
#print axioms StructureCompetition.PencilSelection.SMap.pair
#print axioms StructureCompetition.PencilSelection.smap_poly
#print axioms StructureCompetition.PencilSelection.smap_polynomial
#print axioms StructureCompetition.PencilSelection.SMap.add
#print axioms StructureCompetition.PencilSelection.SMap.mul
#print axioms StructureCompetition.PencilSelection.smap_inv
#print axioms StructureCompetition.PencilSelection.TrialScalar.smap

-- GapRows.lean
#print axioms StructureCompetition.PencilSelection.next_known
#print axioms StructureCompetition.PencilSelection.leading_of_gap
#print axioms StructureCompetition.PencilSelection.rows_of_gap
#print axioms StructureCompetition.PencilSelection.known_quartic

-- Gate.lean
#print axioms StructureCompetition.PencilSelection.one_gate
#print axioms StructureCompetition.PencilSelection.gate_product
#print axioms StructureCompetition.PencilSelection.gate_square
#print axioms StructureCompetition.PencilSelection.gate_generated
#print axioms StructureCompetition.PencilSelection.A_outside
#print axioms StructureCompetition.PencilSelection.Chosen.square
#print axioms StructureCompetition.PencilSelection.choose_fifth

-- GateBudget.lean
#print axioms StructureCompetition.PencilSelection.funded_start
#print axioms StructureCompetition.PencilSelection.Recorded.with_column
#print axioms StructureCompetition.PencilSelection.Recorded.pay_product
#print axioms StructureCompetition.PencilSelection.Funded.step
#print axioms StructureCompetition.PencilSelection.Funded.end_test

-- GateCeiling.lean
#print axioms StructureCompetition.PencilSelection.gate_zero
#print axioms StructureCompetition.PencilSelection.GateHistory.low_count
#print axioms StructureCompetition.PencilSelection.GateHistory.ceiling
#print axioms StructureCompetition.PencilSelection.GateHistory.spent_le
#print axioms StructureCompetition.PencilSelection.Move.doubles
#print axioms StructureCompetition.PencilSelection.GateHistory.pre_room
#print axioms StructureCompetition.PencilSelection.GateHistory.length_seven

-- GateCheck.lean
#print axioms StructureCompetition.PencilSelection.gate_unique

-- GateCleaning.lean
#print axioms StructureCompetition.PencilSelection.constant_in
#print axioms StructureCompetition.PencilSelection.positive_operand
#print axioms StructureCompetition.PencilSelection.clean_factor
#print axioms StructureCompetition.PencilSelection.augment_scale
#print axioms StructureCompetition.PencilSelection.ordered_gate

-- GateFilter.lean
#print axioms StructureCompetition.PencilSelection.Move.choice
#print axioms StructureCompetition.PencilSelection.GateHistory.filtered
#print axioms StructureCompetition.PencilSelection.GateHistory.recognize

-- GateHistory.lean
#print axioms StructureCompetition.PencilSelection.GateHistory.funded
#print axioms StructureCompetition.PencilSelection.GateHistory.program
#print axioms StructureCompetition.PencilSelection.recorded_history
#print axioms StructureCompetition.PencilSelection.GateHistory.card
#print axioms StructureCompetition.PencilSelection.GateHistory.cap
#print axioms StructureCompetition.PencilSelection.GateHistory.realize

-- GatePrice.lean
#print axioms StructureCompetition.PencilSelection.Recorded.twelve
#print axioms StructureCompetition.PencilSelection.Recorded.skipped
#print axioms StructureCompetition.PencilSelection.Recorded.pay_rows

-- GateReadout.lean
#print axioms StructureCompetition.PencilSelection.StandardPair.constants
#print axioms StructureCompetition.PencilSelection.LowBase.output
#print axioms StructureCompetition.PencilSelection.LowBase.readout

-- GateRows.lean
#print axioms StructureCompetition.PencilSelection.gate_initial
#print axioms StructureCompetition.PencilSelection.GateRows.top
#print axioms StructureCompetition.PencilSelection.GateRows.degree
#print axioms StructureCompetition.PencilSelection.GateRows.bounded
#print axioms StructureCompetition.PencilSelection.GateRows.proj_mem
#print axioms StructureCompetition.PencilSelection.GateRows.proj_degree
#print axioms StructureCompetition.PencilSelection.GateRows.rem_degree
#print axioms StructureCompetition.PencilSelection.GateRows.rem_zero
#print axioms StructureCompetition.PencilSelection.GateRows.reconstruct
#print axioms StructureCompetition.PencilSelection.GateRows.enter

-- GaugeRows.lean
#print axioms StructureCompetition.PencilSelection.Scans.low_zero
#print axioms StructureCompetition.PencilSelection.Scans.mid_zero
#print axioms StructureCompetition.PencilSelection.Scans.fourth_square
#print axioms StructureCompetition.PencilSelection.Scans.cross

-- GenericSelection.lean
#print axioms StructureCompetition.PencilSelection.centeredFrom_spec
#print axioms StructureCompetition.PencilSelection.generic_selection
#print axioms StructureCompetition.PencilSelection.generic_individual_and_shared

-- GenuineGuard.lean
#print axioms StructureCompetition.PencilSelection.genuine_parameters
#print axioms StructureCompetition.PencilSelection.genuine_residues
#print axioms StructureCompetition.PencilSelection.genuine_mixed
#print axioms StructureCompetition.PencilSelection.genuine_guards
#print axioms StructureCompetition.PencilSelection.genuine_feasible
#print axioms StructureCompetition.PencilSelection.guarded_contrast

-- GenuinePair.lean
#print axioms StructureCompetition.PencilSelection.genuineH_eq
#print axioms StructureCompetition.PencilSelection.genuineL_eq
#print axioms StructureCompetition.PencilSelection.genuineR_mem
#print axioms StructureCompetition.PencilSelection.genuine_square
#print axioms StructureCompetition.PencilSelection.genuine_standard
#print axioms StructureCompetition.PencilSelection.genuine_joint

-- GenuineRows.lean
#print axioms StructureCompetition.PencilSelection.genuine_first_expansion
#print axioms StructureCompetition.PencilSelection.genuine_second_expansion
#print axioms StructureCompetition.PencilSelection.genuine_first_rows
#print axioms StructureCompetition.PencilSelection.genuine_second_rows
#print axioms StructureCompetition.PencilSelection.genuine_quotient

-- GraphNorm.lean
#print axioms StructureCompetition.PencilSelection.SMap.sub
#print axioms StructureCompetition.PencilSelection.SMap.zero
#print axioms StructureCompetition.PencilSelection.SMap.ne_zero
#print axioms StructureCompetition.PencilSelection.SMap.le
#print axioms StructureCompetition.PencilSelection.SMap.maximum
#print axioms StructureCompetition.PencilSelection.ambient_square
#print axioms StructureCompetition.PencilSelection.smap_ambient_norm
#print axioms StructureCompetition.PencilSelection.smap_trial_norm
#print axioms StructureCompetition.PencilSelection.TrialRows.graph

-- Grid.lean
#print axioms StructureCompetition.PencilSelection.near_floor
#print axioms StructureCompetition.PencilSelection.parity_distance
#print axioms StructureCompetition.PencilSelection.near_unique
#print axioms StructureCompetition.PencilSelection.near_open
#print axioms StructureCompetition.PencilSelection.uniform_intervals

-- GuardPath.lean
#print axioms StructureCompetition.PencilSelection.line_residue
#print axioms StructureCompetition.PencilSelection.ExactMarks.strip
#print axioms StructureCompetition.PencilSelection.ExactMarks.guards
#print axioms StructureCompetition.PencilSelection.guarded_chart_path

-- GuardedDensity.lean
#print axioms StructureCompetition.PencilSelection.marked_guarded_closure
#print axioms StructureCompetition.PencilSelection.marked_guarded_equal
#print axioms StructureCompetition.PencilSelection.ordinary_marked_equal

-- GuardedMarks.lean
#print axioms StructureCompetition.PencilSelection.GuardedMarks.exact
#print axioms StructureCompetition.PencilSelection.GuardedMarks.joint
#print axioms StructureCompetition.PencilSelection.GuardedMarks.zero
#print axioms StructureCompetition.PencilSelection.RawPencil.translated
#print axioms StructureCompetition.PencilSelection.guarded_marked
#print axioms StructureCompetition.PencilSelection.guarded_ordinary
#print axioms StructureCompetition.PencilSelection.ExactMarks.guarded_image
#print axioms StructureCompetition.PencilSelection.guarded_nonempty

-- GuardedSphere.lean
#print axioms StructureCompetition.PencilSelection.bad_no_interior
#print axioms StructureCompetition.PencilSelection.exceptional_cover
#print axioms StructureCompetition.PencilSelection.bad_angle
#print axioms StructureCompetition.PencilSelection.guarded_sphere
#print axioms StructureCompetition.PencilSelection.full_guarded_ae

-- HeadSeries.lean
#print axioms StructureCompetition.PencilSelection.head_coeff
#print axioms StructureCompetition.PencilSelection.head_add
#print axioms StructureCompetition.PencilSelection.head_sub
#print axioms StructureCompetition.PencilSelection.head_scale
#print axioms StructureCompetition.PencilSelection.head_mul
#print axioms StructureCompetition.PencilSelection.head_raise
#print axioms StructureCompetition.PencilSelection.head_constant
#print axioms StructureCompetition.PencilSelection.StandardPair.topF
#print axioms StructureCompetition.PencilSelection.StandardPair.topG
#print axioms StructureCompetition.PencilSelection.StandardPair.cancel
#print axioms StructureCompetition.PencilSelection.series_product
#print axioms StructureCompetition.PencilSelection.StandardPair.recur
#print axioms StructureCompetition.PencilSelection.StandardPair.ratio0

-- HighPivots.lean
#print axioms StructureCompetition.PencilSelection.small_strip_minor
#print axioms StructureCompetition.PencilSelection.SixPair.third_eight
#print axioms StructureCompetition.PencilSelection.SixPair.fourth_ten
#print axioms StructureCompetition.PencilSelection.SixPair.strip

-- HighStrip.lean
#print axioms StructureCompetition.PencilSelection.below_iff
#print axioms StructureCompetition.PencilSelection.below_subset
#print axioms StructureCompetition.PencilSelection.highStrip_le
#print axioms StructureCompetition.PencilSelection.highStrip_of
#print axioms StructureCompetition.PencilSelection.Peak.part
#print axioms StructureCompetition.PencilSelection.Peak.strip_square
#print axioms StructureCompetition.PencilSelection.FastFour.strip_sixteen
#print axioms StructureCompetition.PencilSelection.FastFour.sixteen_shape

-- IndependentReduction.lean
#print axioms StructureCompetition.PencilSelection.IndependentSeven.transfer
#print axioms StructureCompetition.PencilSelection.IndependentSeven.price_iff

-- IndependentTargets.lean
#print axioms StructureCompetition.PencilSelection.countable_relations
#print axioms StructureCompetition.PencilSelection.data_surjective
#print axioms StructureCompetition.PencilSelection.relation_polynomial
#print axioms StructureCompetition.PencilSelection.relation_nonzero
#print axioms StructureCompetition.PencilSelection.independent_ae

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

-- IndividualCosts.lean
#print axioms StructureCompetition.PencilSelection.SelectedPlane.individual
#print axioms StructureCompetition.PencilSelection.SelectedPlane.individual_costs
#print axioms StructureCompetition.PencilSelection.OptimalPlane.robust
#print axioms StructureCompetition.PencilSelection.TailData.optimal

-- IndividualGap.lean
#print axioms StructureCompetition.PencilSelection.degreeOutputs_nonempty
#print axioms StructureCompetition.PencilSelection.degreeOutputs_mono
#print axioms StructureCompetition.PencilSelection.individuallyExact.closed
#print axioms StructureCompetition.PencilSelection.individuallyClosed.window
#print axioms StructureCompetition.PencilSelection.firstWindow_continuous
#print axioms StructureCompetition.PencilSelection.first_closure
#print axioms StructureCompetition.PencilSelection.first_robust

-- InitialRows.lean
#print axioms StructureCompetition.PencilSelection.initialTable_apply
#print axioms StructureCompetition.PencilSelection.StandardPair.initial
#print axioms StructureCompetition.PencilSelection.initial_read
#print axioms StructureCompetition.PencilSelection.initial_minor

-- IsolatedPair.lean
#print axioms StructureCompetition.PencilSelection.seed_isolated
#print axioms StructureCompetition.PencilSelection.Scans.unique_direction
#print axioms StructureCompetition.PencilSelection.IsolatedPair.no_second

-- Isolation.lean
#print axioms StructureCompetition.PencilSelection.power_bound
#print axioms StructureCompetition.PencilSelection.evaluation_bound
#print axioms StructureCompetition.PencilSelection.positive_sextic
#print axioms StructureCompetition.PencilSelection.isolated

-- JetArithmetic.lean
#print axioms StructureCompetition.PencilSelection.jetRadius_pos
#print axioms StructureCompetition.PencilSelection.box_center
#print axioms StructureCompetition.PencilSelection.jetScale_pos
#print axioms StructureCompetition.PencilSelection.jetScale_add
#print axioms StructureCompetition.PencilSelection.jetScale_raise
#print axioms StructureCompetition.PencilSelection.jetAdd_value
#print axioms StructureCompetition.PencilSelection.jetAdd_entry
#print axioms StructureCompetition.PencilSelection.jetAdd_evaluate
#print axioms StructureCompetition.PencilSelection.jetMul_value
#print axioms StructureCompetition.PencilSelection.jetMul_entry
#print axioms StructureCompetition.PencilSelection.jetMul_evaluate

-- JetBounds.lean
#print axioms StructureCompetition.PencilSelection.JetModels.at_center
#print axioms StructureCompetition.PencilSelection.JetModels.to_center
#print axioms StructureCompetition.PencilSelection.JetModels.add
#print axioms StructureCompetition.PencilSelection.abs_product_bound
#print axioms StructureCompetition.PencilSelection.JetModels.mul_bound
#print axioms StructureCompetition.PencilSelection.JetModels.times_center
#print axioms StructureCompetition.PencilSelection.JetModels.mul

-- JetCertificate.lean
#print axioms StructureCompetition.PencilSelection.checked_row
#print axioms StructureCompetition.PencilSelection.certify_seed
#print axioms StructureCompetition.PencilSelection.certified_system

-- JetChart.lean

-- JetContraction.lean
#print axioms StructureCompetition.PencilSelection.SeedSystem.shrink
#print axioms StructureCompetition.PencilSelection.SeedSystem.inside
#print axioms StructureCompetition.PencilSelection.SeedSystem.preimage
#print axioms StructureCompetition.PencilSelection.SeedSystem.injective

-- JetEnclosure.lean
#print axioms StructureCompetition.PencilSelection.JetModels.enclosed
#print axioms StructureCompetition.PencilSelection.checkedFirst_val
#print axioms StructureCompetition.PencilSelection.checkedSecond_val
#print axioms StructureCompetition.PencilSelection.checkedSum_val

-- JetLinear.lean
#print axioms StructureCompetition.PencilSelection.jet_sum_bound
#print axioms StructureCompetition.PencilSelection.rowValue_coeffs
#print axioms StructureCompetition.PencilSelection.rowValue_bound
#print axioms StructureCompetition.PencilSelection.multiplier_bound
#print axioms StructureCompetition.PencilSelection.multiplier_model
#print axioms StructureCompetition.PencilSelection.checkCount_spec

-- JetNumbers.lean
#print axioms StructureCompetition.PencilSelection.jetSeed_ok
#print axioms StructureCompetition.PencilSelection.jetMatrix_ok

-- JetPolynomial.lean
#print axioms StructureCompetition.PencilSelection.PolyModels.row
#print axioms StructureCompetition.PencilSelection.JetModels.singleton
#print axioms StructureCompetition.PencilSelection.PolyModels.shift
#print axioms StructureCompetition.PencilSelection.PolyModels.plus
#print axioms StructureCompetition.PencilSelection.PolyModels.times
#print axioms StructureCompetition.PencilSelection.PolyModels.product

-- JetRowCheck.lean
#print axioms StructureCompetition.PencilSelection.dyadic_bound
#print axioms StructureCompetition.PencilSelection.entry_checked
#print axioms StructureCompetition.PencilSelection.jet_checked
#print axioms StructureCompetition.PencilSelection.CheckedJet.difference
#print axioms StructureCompetition.PencilSelection.CheckedJet.error

-- JetSeeds.lean
#print axioms StructureCompetition.PencilSelection.jetUnit_pos
#print axioms StructureCompetition.PencilSelection.slot_abs
#print axioms StructureCompetition.PencilSelection.seedGood.bound
#print axioms StructureCompetition.PencilSelection.jet_constant
#print axioms StructureCompetition.PencilSelection.models_nil
#print axioms StructureCompetition.PencilSelection.models_one
#print axioms StructureCompetition.PencilSelection.models_half
#print axioms StructureCompetition.PencilSelection.jetParam_evaluate
#print axioms StructureCompetition.PencilSelection.slot_sub
#print axioms StructureCompetition.PencilSelection.seedGood.model

-- JetWeights.lean
#print axioms StructureCompetition.PencilSelection.jetScalar_le
#print axioms StructureCompetition.PencilSelection.weighted_model
#print axioms StructureCompetition.PencilSelection.weighted_eq
#print axioms StructureCompetition.PencilSelection.weighted_zero
#print axioms StructureCompetition.PencilSelection.weighted_head
#print axioms StructureCompetition.PencilSelection.PolyModels.dot
#print axioms StructureCompetition.PencilSelection.weighted_sum

-- LiftTwenty.lean
#print axioms StructureCompetition.PencilSelection.monicTwelve_difference
#print axioms StructureCompetition.PencilSelection.lift_drop
#print axioms StructureCompetition.PencilSelection.lift_position
#print axioms StructureCompetition.PencilSelection.lifted_marks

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

-- Logarithms.lean
#print axioms StructureCompetition.PencilSelection.log_product
#print axioms StructureCompetition.PencilSelection.MonicBlock.leading
#print axioms StructureCompetition.PencilSelection.MonicBlock.centered
#print axioms StructureCompetition.PencilSelection.logDrops_mul
#print axioms StructureCompetition.PencilSelection.logDrops_eq
#print axioms StructureCompetition.PencilSelection.logDrops_quartic

-- Low.lean
#print axioms StructureCompetition.PencilSelection.oneProduct_mono
#print axioms StructureCompetition.PencilSelection.program_extend
#print axioms StructureCompetition.PencilSelection.low_mem
#print axioms StructureCompetition.PencilSelection.low_iff
#print axioms StructureCompetition.PencilSelection.low_bounded
#print axioms StructureCompetition.PencilSelection.high_preserved
#print axioms StructureCompetition.PencilSelection.low_product
#print axioms StructureCompetition.PencilSelection.high_product

-- LowBase.lean
#print axioms StructureCompetition.PencilSelection.GateHistory.low
#print axioms StructureCompetition.PencilSelection.LowBase.translate
#print axioms StructureCompetition.PencilSelection.LowBase.change
#print axioms StructureCompetition.PencilSelection.LowBase.ordinary

-- LowDistinct.lean
#print axioms StructureCompetition.PencilSelection.drop_last
#print axioms StructureCompetition.PencilSelection.early_cubic
#print axioms StructureCompetition.PencilSelection.small_old
#print axioms StructureCompetition.PencilSelection.low_zero
#print axioms StructureCompetition.PencilSelection.correct_zero
#print axioms StructureCompetition.PencilSelection.correct_add

-- LowerReading.lean
#print axioms StructureCompetition.PencilSelection.Sextic.ratio_eq
#print axioms StructureCompetition.PencilSelection.Sextic.split
#print axioms StructureCompetition.PencilSelection.lower_reading

-- MarkCoordinates.lean
#print axioms StructureCompetition.PencilSelection.mark_recovery
#print axioms StructureCompetition.PencilSelection.MarkValue.restore
#print axioms StructureCompetition.PencilSelection.genuine_restore
#print axioms StructureCompetition.PencilSelection.ExactMarks.joint

-- MarkPath.lean
#print axioms StructureCompetition.PencilSelection.line_old
#print axioms StructureCompetition.PencilSelection.MarkValue.line
#print axioms StructureCompetition.PencilSelection.MarkValue.square
#print axioms StructureCompetition.PencilSelection.MarkValue.monic
#print axioms StructureCompetition.PencilSelection.MarkValue.drop
#print axioms StructureCompetition.PencilSelection.genuine_marks

-- MarkedClosure.lean
#print axioms StructureCompetition.PencilSelection.marked_lift_limit
#print axioms StructureCompetition.PencilSelection.ChartPair.limit
#print axioms StructureCompetition.PencilSelection.ordinary_in_marked_closure
#print axioms StructureCompetition.PencilSelection.marked_nonempty

-- MarkedComparison.lean
#print axioms StructureCompetition.PencilSelection.RawPencil.marked_comparison
#print axioms StructureCompetition.PencilSelection.weakCosts_nonempty
#print axioms StructureCompetition.PencilSelection.weakCosts_lower
#print axioms StructureCompetition.PencilSelection.marked_le_weak
#print axioms StructureCompetition.PencilSelection.weakPrice_le
#print axioms StructureCompetition.PencilSelection.marked_comparison

-- MarkedOutput.lean
#print axioms StructureCompetition.PencilSelection.MarkedOutput.actual
#print axioms StructureCompetition.PencilSelection.marked_actual
#print axioms StructureCompetition.PencilSelection.StandardPair.lift
#print axioms StructureCompetition.PencilSelection.marked_of_lift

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

-- MinorLimit.lean
#print axioms StructureCompetition.PencilSelection.CoeffLimit.mixedMinor_tendsto

-- MixedElimination.lean
#print axioms StructureCompetition.PencilSelection.MixedRows.symmetric
#print axioms StructureCompetition.PencilSelection.MixedRows.parameters
#print axioms StructureCompetition.PencilSelection.MixedRows.minor
#print axioms StructureCompetition.PencilSelection.threeMinor_column

-- MixedGuard.lean
#print axioms StructureCompetition.PencilSelection.readOdd_eq
#print axioms StructureCompetition.PencilSelection.MixedShape.square_low
#print axioms StructureCompetition.PencilSelection.MixedShape.read
#print axioms StructureCompetition.PencilSelection.MixedShape.minor_zero
#print axioms StructureCompetition.PencilSelection.SixPair.mixed_zero

-- MixedRows.lean
#print axioms StructureCompetition.PencilSelection.MixedShape.first_rows
#print axioms StructureCompetition.PencilSelection.MixedShape.rows

-- MixedSeries.lean
#print axioms StructureCompetition.PencilSelection.head_scalar
#print axioms StructureCompetition.PencilSelection.multiplier_cap
#print axioms StructureCompetition.PencilSelection.MixedShape.cancel
#print axioms StructureCompetition.PencilSelection.MixedShape.series

-- MixedShape.lean
#print axioms StructureCompetition.PencilSelection.SixteenModel.low_twenty
#print axioms StructureCompetition.PencilSelection.SixteenModel.upper_shape
#print axioms StructureCompetition.PencilSelection.SixPair.mixed

-- MonomialSolution.lean
#print axioms StructureCompetition.PencilSelection.WeakRecipe.centered
#print axioms StructureCompetition.PencilSelection.centered44.ext
#print axioms StructureCompetition.PencilSelection.seedU_zero
#print axioms StructureCompetition.PencilSelection.seed_recipe
#print axioms StructureCompetition.PencilSelection.monomial_solution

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

-- MovingCollision.lean
#print axioms StructureCompetition.PencilSelection.AlongPrefix.fit_head
#print axioms StructureCompetition.PencilSelection.collision_eq
#print axioms StructureCompetition.PencilSelection.collision_mem
#print axioms StructureCompetition.PencilSelection.AlongPrefix.fit_all

-- MovingColumns.lean
#print axioms StructureCompetition.PencilSelection.AlongPrefix.axis
#print axioms StructureCompetition.PencilSelection.AlongPrefix.line
#print axioms StructureCompetition.PencilSelection.AlongPrefix.track_u
#print axioms StructureCompetition.PencilSelection.AlongPrefix.track_v
#print axioms StructureCompetition.PencilSelection.AlongPrefix.fit_low
#print axioms StructureCompetition.PencilSelection.AlongPrefix.fit_mid

-- MovingFifth.lean
#print axioms StructureCompetition.PencilSelection.AlongPrefix.quartic
#print axioms StructureCompetition.PencilSelection.AlongPrefix.wideFit
#print axioms StructureCompetition.PencilSelection.IsolatedPair.delete

-- MovingInputs.lean
#print axioms StructureCompetition.PencilSelection.movingInput_exists
#print axioms StructureCompetition.PencilSelection.movingInput_mem
#print axioms StructureCompetition.PencilSelection.movingInput_product
#print axioms StructureCompetition.PencilSelection.observe_eq
#print axioms StructureCompetition.PencilSelection.Scans.axis_X

-- MovingOrigin.lean
#print axioms StructureCompetition.PencilSelection.reference_q
#print axioms StructureCompetition.PencilSelection.reference_e
#print axioms StructureCompetition.PencilSelection.reference_u
#print axioms StructureCompetition.PencilSelection.reference_v
#print axioms StructureCompetition.PencilSelection.reference_axis
#print axioms StructureCompetition.PencilSelection.reference_fourth
#print axioms StructureCompetition.PencilSelection.reference_valid
#print axioms StructureCompetition.PencilSelection.Data.axis_mem
#print axioms StructureCompetition.PencilSelection.Data.fourth_mem
#print axioms StructureCompetition.PencilSelection.Data.axis_square
#print axioms StructureCompetition.PencilSelection.NormalPrefix.along
#print axioms StructureCompetition.PencilSelection.reference_along

-- MovingRank.lean
#print axioms StructureCompetition.PencilSelection.table_low_le
#print axioms StructureCompetition.PencilSelection.Valid.midTable_le
#print axioms StructureCompetition.PencilSelection.Valid.allTable_le
#print axioms StructureCompetition.PencilSelection.AlongPrefix.low_eq
#print axioms StructureCompetition.PencilSelection.AlongPrefix.mid_eq
#print axioms StructureCompetition.PencilSelection.AlongPrefix.all_eq
#print axioms StructureCompetition.PencilSelection.AlongPrefix.square

-- MovingSixth.lean
#print axioms StructureCompetition.PencilSelection.IsolatedPair.sixth_impossible

-- NearbyTrials.lean
#print axioms StructureCompetition.PencilSelection.RawPencil.guarded
#print axioms StructureCompetition.PencilSelection.GuardedTrial.nearby
#print axioms StructureCompetition.PencilSelection.GuardedTrial.bounds

-- Observed.lean
#print axioms StructureCompetition.PencilSelection.combo_exists
#print axioms StructureCompetition.PencilSelection.combo_mem
#print axioms StructureCompetition.PencilSelection.combo_mul
#print axioms StructureCompetition.PencilSelection.Reads.four_zero
#print axioms StructureCompetition.PencilSelection.trace_eq
#print axioms StructureCompetition.PencilSelection.Reads.combo_value
#print axioms StructureCompetition.PencilSelection.Reads.product_trace
#print axioms StructureCompetition.PencilSelection.Reads.vanish

-- OddRows.lean
#print axioms StructureCompetition.PencilSelection.OddRows.restore
#print axioms StructureCompetition.PencilSelection.HalfRows.restore

-- OldColumn.lean
#print axioms StructureCompetition.PencilSelection.RatioShift.alpha
#print axioms StructureCompetition.PencilSelection.RatioShift.beta
#print axioms StructureCompetition.PencilSelection.RatioShift.minor
#print axioms StructureCompetition.PencilSelection.ratio_shift

-- OldQuotient.lean
#print axioms StructureCompetition.PencilSelection.old_quotient
#print axioms StructureCompetition.PencilSelection.old_series_entry
#print axioms StructureCompetition.PencilSelection.old_series_rows

-- OldRetraction.lean
#print axioms StructureCompetition.PencilSelection.retraction_apply
#print axioms StructureCompetition.PencilSelection.retraction_mem
#print axioms StructureCompetition.PencilSelection.retraction_early
#print axioms StructureCompetition.PencilSelection.ReducedBasis.retraction_fixed
#print axioms StructureCompetition.PencilSelection.prefixRetraction_weak

-- OldRows.lean
#print axioms StructureCompetition.PencilSelection.weak_center_G
#print axioms StructureCompetition.PencilSelection.weak_leading_F
#print axioms StructureCompetition.PencilSelection.old_rows
#print axioms StructureCompetition.PencilSelection.weak_ratio1

-- OneDirection.lean
#print axioms StructureCompetition.PencilSelection.TailData.analytic_dilate
#print axioms StructureCompetition.PencilSelection.TailData.analytic
#print axioms StructureCompetition.PencilSelection.one_direction
#print axioms StructureCompetition.PencilSelection.one_direction_target

-- OneRule.lean
#print axioms StructureCompetition.PencilSelection.positions_exist
#print axioms StructureCompetition.PencilSelection.bounded_fixed
#print axioms StructureCompetition.PencilSelection.no_single_rule
#print axioms StructureCompetition.PencilSelection.no_compact_rule

-- OnlyMark.lean
#print axioms StructureCompetition.PencilSelection.Scans.distinct
#print axioms StructureCompetition.PencilSelection.normalized_only
#print axioms StructureCompetition.PencilSelection.scaledPrefix_back
#print axioms StructureCompetition.PencilSelection.dilate_back
#print axioms StructureCompetition.PencilSelection.oneProduct.scale
#print axioms StructureCompetition.PencilSelection.oneProduct.constant
#print axioms StructureCompetition.PencilSelection.normalized_scale

-- OpenFromError.lean
#print axioms StructureCompetition.PencilSelection.FirstError.fill
#print axioms StructureCompetition.PencilSelection.FirstError.injective
#print axioms StructureCompetition.PencilSelection.FirstError.open_range

-- OrdinaryGuard.lean
#print axioms StructureCompetition.PencilSelection.PairGuards.eventually
#print axioms StructureCompetition.PencilSelection.PairGuards.ordinary
#print axioms StructureCompetition.PencilSelection.PairGuards.closure

-- OrdinaryOutput.lean
#print axioms StructureCompetition.PencilSelection.OrdinaryPair.prefix_bound
#print axioms StructureCompetition.PencilSelection.StandardPair.product_degree
#print axioms StructureCompetition.PencilSelection.OrdinaryOutput.actual
#print axioms StructureCompetition.PencilSelection.ordinary_actual
#print axioms StructureCompetition.PencilSelection.OrdinaryOutput.scale
#print axioms StructureCompetition.PencilSelection.RawPencil.old_bound
#print axioms StructureCompetition.PencilSelection.RawPencil.trial

-- PairAlign.lean
#print axioms StructureCompetition.PencilSelection.SixPair.old_aligned
#print axioms StructureCompetition.PencilSelection.SixPair.serial_rows
#print axioms StructureCompetition.PencilSelection.SixPair.two_rows
#print axioms StructureCompetition.PencilSelection.SixPair.center

-- PairDichotomy.lean
#print axioms StructureCompetition.PencilSelection.Joint24.zero
#print axioms StructureCompetition.PencilSelection.StandardPair.independent
#print axioms StructureCompetition.PencilSelection.dependent_joint
#print axioms StructureCompetition.PencilSelection.pair_dichotomy

-- PairDistance.lean
#print axioms StructureCompetition.PencilSelection.joint_nonempty
#print axioms StructureCompetition.PencilSelection.fixed_mem
#print axioms StructureCompetition.PencilSelection.fixed_nonempty
#print axioms StructureCompetition.PencilSelection.Joint24.bounds
#print axioms StructureCompetition.PencilSelection.rho24_fixed
#print axioms StructureCompetition.PencilSelection.rho24_eq

-- PairHeads.lean
#print axioms StructureCompetition.PencilSelection.pair_decompose
#print axioms StructureCompetition.PencilSelection.pair_span_le
#print axioms StructureCompetition.PencilSelection.pair_minor
#print axioms StructureCompetition.PencilSelection.remove_scalar_mem
#print axioms StructureCompetition.PencilSelection.pair_change
#print axioms StructureCompetition.PencilSelection.pair_upper
#print axioms StructureCompetition.PencilSelection.pair_lower

-- PairIndependence.lean
#print axioms StructureCompetition.PencilSelection.independent_minor
#print axioms StructureCompetition.PencilSelection.StandardPair.minor
#print axioms StructureCompetition.PencilSelection.IndependentMod.head
#print axioms StructureCompetition.PencilSelection.IndependentMod.normalize
#print axioms StructureCompetition.PencilSelection.StandardPair.old
#print axioms StructureCompetition.PencilSelection.positive_pair_of_shifts

-- PairLimit.lean
#print axioms StructureCompetition.PencilSelection.CoeffLimit.pack
#print axioms StructureCompetition.PencilSelection.unpack_joint
#print axioms StructureCompetition.PencilSelection.JointLimit.zero
#print axioms StructureCompetition.PencilSelection.rho24_zero_iff
#print axioms StructureCompetition.PencilSelection.mix_degree
#print axioms StructureCompetition.PencilSelection.Joint24.mix
#print axioms StructureCompetition.PencilSelection.CoeffLimit.mix
#print axioms StructureCompetition.PencilSelection.JointLimit.mix

-- PairNormalization.lean
#print axioms StructureCompetition.PencilSelection.CoeffLimit.monicAt
#print axioms StructureCompetition.PencilSelection.CoeffLimit.head
#print axioms StructureCompetition.PencilSelection.CoeffLimit.erase
#print axioms StructureCompetition.PencilSelection.JointLimit.standard
#print axioms StructureCompetition.PencilSelection.Joint24.trace
#print axioms StructureCompetition.PencilSelection.positive_pair_of_standard

-- PairObstruction.lean
#print axioms StructureCompetition.PencilSelection.old_minor
#print axioms StructureCompetition.PencilSelection.PairGuards.old
#print axioms StructureCompetition.PencilSelection.old_plane
#print axioms StructureCompetition.PencilSelection.pair_obstruction

-- PairPenalty.lean
#print axioms StructureCompetition.PencilSelection.moving_chart
#print axioms StructureCompetition.PencilSelection.moving_greatest
#print axioms StructureCompetition.PencilSelection.pair_penalty

-- PairTranslation.lean
#print axioms StructureCompetition.PencilSelection.taylor_initial
#print axioms StructureCompetition.PencilSelection.Program.translate
#print axioms StructureCompetition.PencilSelection.Joint24.translate
#print axioms StructureCompetition.PencilSelection.StandardPair.translate
#print axioms StructureCompetition.PencilSelection.translated_row
#print axioms StructureCompetition.PencilSelection.CoeffLimit.translate
#print axioms StructureCompetition.PencilSelection.StandardPair.centered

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

-- ParameterCover.lean
#print axioms StructureCompetition.PencilSelection.parameter_cover
#print axioms StructureCompetition.PencilSelection.exact_of_separated
#print axioms StructureCompetition.PencilSelection.ExactMarks.usable

-- ParameterImage.lean
#print axioms StructureCompetition.PencilSelection.Active44.exact
#print axioms StructureCompetition.PencilSelection.Active44.output
#print axioms StructureCompetition.PencilSelection.Active44.degree
#print axioms StructureCompetition.PencilSelection.active_iff

-- Partners.lean
#print axioms StructureCompetition.PencilSelection.IsMark.marked
#print axioms StructureCompetition.PencilSelection.IsMark.genuine
#print axioms StructureCompetition.PencilSelection.IsCenter.realize
#print axioms StructureCompetition.PencilSelection.EntryAnalytic.partners

-- PathRows.lean
#print axioms StructureCompetition.PencilSelection.along_const
#print axioms StructureCompetition.PencilSelection.along_id
#print axioms StructureCompetition.PencilSelection.ArcScalar.congr
#print axioms StructureCompetition.PencilSelection.ArcScalar.add
#print axioms StructureCompetition.PencilSelection.ArcScalar.mul
#print axioms StructureCompetition.PencilSelection.ArcScalar.sub
#print axioms StructureCompetition.PencilSelection.ArcScalar.inv
#print axioms StructureCompetition.PencilSelection.path_const
#print axioms StructureCompetition.PencilSelection.PathRows.add
#print axioms StructureCompetition.PencilSelection.PathRows.sub
#print axioms StructureCompetition.PencilSelection.PathRows.mul
#print axioms StructureCompetition.PencilSelection.PathRows.scale
#print axioms StructureCompetition.PencilSelection.PathRows.limit
#print axioms StructureCompetition.PencilSelection.blend_left
#print axioms StructureCompetition.PencilSelection.blend_right
#print axioms StructureCompetition.PencilSelection.along_blend

-- PathTests.lean
#print axioms StructureCompetition.PencilSelection.PathRows.linear
#print axioms StructureCompetition.PencilSelection.PathRows.pair_linear
#print axioms StructureCompetition.PencilSelection.TrialScalar.path
#print axioms StructureCompetition.PencilSelection.TrialScalar.path_ne
#print axioms StructureCompetition.PencilSelection.GuardedTrial.path

-- PeakPatterns.lean
#print axioms StructureCompetition.PencilSelection.FastFour.pattern
#print axioms StructureCompetition.PencilSelection.FastFour.bound
#print axioms StructureCompetition.PencilSelection.FastFour.spectrum
#print axioms StructureCompetition.PencilSelection.FastFour.product

-- Peaks.lean
#print axioms StructureCompetition.PencilSelection.last_product
#print axioms StructureCompetition.PencilSelection.product_natDegree
#print axioms StructureCompetition.PencilSelection.high_augment
#print axioms StructureCompetition.PencilSelection.Peak.sum
#print axioms StructureCompetition.PencilSelection.Peak.bound
#print axioms StructureCompetition.PencilSelection.Peak.max
#print axioms StructureCompetition.PencilSelection.Peak.drop
#print axioms StructureCompetition.PencilSelection.Peak.degrees
#print axioms StructureCompetition.PencilSelection.fast_four

-- PenaltyIdentity.lean
#print axioms StructureCompetition.PencilSelection.restrictedCosts_sub
#print axioms StructureCompetition.PencilSelection.guarded_zero_cost
#print axioms StructureCompetition.PencilSelection.restricted_penalty
#print axioms StructureCompetition.PencilSelection.penalty_identity
#print axioms StructureCompetition.PencilSelection.penalty_one_mark
#print axioms StructureCompetition.PencilSelection.weakPrice_eq

-- PivotAlignment.lean
#print axioms StructureCompetition.PencilSelection.GateRows.lower_at
#print axioms StructureCompetition.PencilSelection.GateRows.align4
#print axioms StructureCompetition.PencilSelection.GateRows.small_align
#print axioms StructureCompetition.PencilSelection.GateRows.octic_align
#print axioms StructureCompetition.PencilSelection.GateRows.align8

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

-- PlaneClosure.lean
#print axioms StructureCompetition.PencilSelection.IsolatedPair.limit_fifth
#print axioms StructureCompetition.PencilSelection.IsolatedPair.no_flag
#print axioms StructureCompetition.PencilSelection.IsolatedPair.no_grass
#print axioms StructureCompetition.PencilSelection.normalized_no_grass

-- PlaneNormal.lean
#print axioms StructureCompetition.PencilSelection.flag_quartic
#print axioms StructureCompetition.PencilSelection.flag_generator
#print axioms StructureCompetition.PencilSelection.StandardPair.normal

-- PlaneStages.lean
#print axioms StructureCompetition.PencilSelection.StandardPair.low_plane
#print axioms StructureCompetition.PencilSelection.StandardPair.low_octic
#print axioms StructureCompetition.PencilSelection.StandardPair.low_start
#print axioms StructureCompetition.PencilSelection.plane_limit_degree
#print axioms StructureCompetition.PencilSelection.StandardPair.limit_E
#print axioms StructureCompetition.PencilSelection.StandardPair.limit_U
#print axioms StructureCompetition.PencilSelection.StandardPair.limit_V
#print axioms StructureCompetition.PencilSelection.StandardPair.limit_W

-- Polar.lean
#print axioms StructureCompetition.PencilSelection.solve_polar
#print axioms StructureCompetition.PencilSelection.polar_surjective

-- PolarChart.lean
#print axioms StructureCompetition.PencilSelection.PolarFrame.upper
#print axioms StructureCompetition.PencilSelection.PolarFrame.marks
#print axioms StructureCompetition.PencilSelection.PolarPair.marked
#print axioms StructureCompetition.PencilSelection.PolarOutput.marked

-- PolarFrame.lean
#print axioms StructureCompetition.PencilSelection.polar_plus
#print axioms StructureCompetition.PencilSelection.polar_minus
#print axioms StructureCompetition.PencilSelection.PolarFrame.coordinates
#print axioms StructureCompetition.PencilSelection.PolarFrame.genuine
#print axioms StructureCompetition.PencilSelection.PolarFrame.lower

-- PolarInverse.lean
#print axioms StructureCompetition.PencilSelection.marked_twenty
#print axioms StructureCompetition.PencilSelection.polar_old
#print axioms StructureCompetition.PencilSelection.polar_of_ordered
#print axioms StructureCompetition.PencilSelection.polar_pair_iff
#print axioms StructureCompetition.PencilSelection.polar_output_iff

-- PolarPositions.lean
#print axioms StructureCompetition.PencilSelection.slots_mem
#print axioms StructureCompetition.PencilSelection.slots_iff
#print axioms StructureCompetition.PencilSelection.slots_upper
#print axioms StructureCompetition.PencilSelection.slots_offset
#print axioms StructureCompetition.PencilSelection.constant_old
#print axioms StructureCompetition.PencilSelection.strip_difference
#print axioms StructureCompetition.PencilSelection.mark_offsets

-- PolarSplit.lean
#print axioms StructureCompetition.PencilSelection.midpoint_slot
#print axioms StructureCompetition.PencilSelection.secant_slot
#print axioms StructureCompetition.PencilSelection.midpoint_both
#print axioms StructureCompetition.PencilSelection.secant_both
#print axioms StructureCompetition.PencilSelection.secant_unit
#print axioms StructureCompetition.PencilSelection.polar_split

-- PolynomialImage.lean
#print axioms StructureCompetition.PencilSelection.polar_rows
#print axioms StructureCompetition.PencilSelection.base_rows
#print axioms StructureCompetition.PencilSelection.vector_graph
#print axioms StructureCompetition.PencilSelection.ParamRows.vector_graph
#print axioms StructureCompetition.PencilSelection.semi_active
#print axioms StructureCompetition.PencilSelection.translated_graph
#print axioms StructureCompetition.PencilSelection.Active44.value

-- PolynomialNull.lean
#print axioms StructureCompetition.PencilSelection.polynomial_continuous
#print axioms StructureCompetition.PencilSelection.line_ae_ne
#print axioms StructureCompetition.PencilSelection.polynomial_ae_ne

-- PolynomialRows.lean
#print axioms StructureCompetition.PencilSelection.coordinate
#print axioms StructureCompetition.PencilSelection.polynomial_constant
#print axioms StructureCompetition.PencilSelection.ParamRows.add
#print axioms StructureCompetition.PencilSelection.ParamRows.sub
#print axioms StructureCompetition.PencilSelection.ParamRows.mul
#print axioms StructureCompetition.PencilSelection.ParamRows.scale
#print axioms StructureCompetition.PencilSelection.ParamRows.square
#print axioms StructureCompetition.PencilSelection.parameter_octic
#print axioms StructureCompetition.PencilSelection.parameter_quartic
#print axioms StructureCompetition.PencilSelection.parameter_twelve
#print axioms StructureCompetition.PencilSelection.parameter_slots
#print axioms StructureCompetition.PencilSelection.parameter_old
#print axioms StructureCompetition.PencilSelection.parameter_residue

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

-- PrefixCenter.lean
#print axioms StructureCompetition.PencilSelection.Peak.include
#print axioms StructureCompetition.PencilSelection.Peak.self
#print axioms StructureCompetition.PencilSelection.Peak.extend
#print axioms StructureCompetition.PencilSelection.FastFour.second_aligned
#print axioms StructureCompetition.PencilSelection.FastFour.third_aligned
#print axioms StructureCompetition.PencilSelection.FastFour.fourth_sixteen
#print axioms StructureCompetition.PencilSelection.FastFour.twelve_factors
#print axioms StructureCompetition.PencilSelection.FastFour.fourth_twelve
#print axioms StructureCompetition.PencilSelection.FastFour.low4
#print axioms StructureCompetition.PencilSelection.FastFour.low8

-- PrefixPath.lean
#print axioms StructureCompetition.PencilSelection.prefixLine_left
#print axioms StructureCompetition.PencilSelection.prefixLine_right
#print axioms StructureCompetition.PencilSelection.line_H
#print axioms StructureCompetition.PencilSelection.line_L
#print axioms StructureCompetition.PencilSelection.line_T
#print axioms StructureCompetition.PencilSelection.interpolates_const
#print axioms StructureCompetition.PencilSelection.Interpolates.augment
#print axioms StructureCompetition.PencilSelection.line_U
#print axioms StructureCompetition.PencilSelection.line_V
#print axioms StructureCompetition.PencilSelection.monic_offset
#print axioms StructureCompetition.PencilSelection.line_twelve

-- Prescription.lean
#print axioms StructureCompetition.PencilSelection.AnalyticPlan.comp
#print axioms StructureCompetition.PencilSelection.Fit.scale
#print axioms StructureCompetition.PencilSelection.Fit.finite
#print axioms StructureCompetition.PencilSelection.Fit.reciprocal

-- Price.lean
#print axioms StructureCompetition.PencilSelection.GuardedTrial.local_cost
#print axioms StructureCompetition.PencilSelection.comparison_closed
#print axioms StructureCompetition.PencilSelection.comparison_lower
#print axioms StructureCompetition.PencilSelection.ComparisonCost.price
#print axioms StructureCompetition.PencilSelection.GuardedTrial.cost
#print axioms StructureCompetition.PencilSelection.GuardedTrial.price_pos
#print axioms StructureCompetition.PencilSelection.GuardedTrial.local_bound

-- ProductPosition.lean
#print axioms StructureCompetition.PencilSelection.StandardPair.mark_rows
#print axioms StructureCompetition.PencilSelection.StandardPair.high_mark
#print axioms StructureCompetition.PencilSelection.StandardPair.low_mark
#print axioms StructureCompetition.PencilSelection.StandardPair.position_cases

-- ProductReadings.lean
#print axioms StructureCompetition.PencilSelection.Scans.inputs
#print axioms StructureCompetition.PencilSelection.Scans.pass
#print axioms StructureCompetition.PencilSelection.observe_add
#print axioms StructureCompetition.PencilSelection.Scans.eq
#print axioms StructureCompetition.PencilSelection.Scans.unique_mark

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

-- ProgramScale.lean
#print axioms StructureCompetition.PencilSelection.initial_dilate
#print axioms StructureCompetition.PencilSelection.Program.dilated
#print axioms StructureCompetition.PencilSelection.CoeffLimit.dilate
#print axioms StructureCompetition.PencilSelection.dilate_plane

-- QuarticSeries.lean
#print axioms StructureCompetition.PencilSelection.quartic_series
#print axioms StructureCompetition.PencilSelection.quartic_coeff
#print axioms StructureCompetition.PencilSelection.mixedRow_eq
#print axioms StructureCompetition.PencilSelection.mixedRow_high
#print axioms StructureCompetition.PencilSelection.MixedShape.entry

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

-- RatioExtension.lean
#print axioms StructureCompetition.PencilSelection.StandardPair.iterate
#print axioms StructureCompetition.PencilSelection.StandardPair.extended
#print axioms StructureCompetition.PencilSelection.Pivotal.ratio_eq
#print axioms StructureCompetition.PencilSelection.TrialRows.iterate
#print axioms StructureCompetition.PencilSelection.Pivotal.ratio_rule
#print axioms StructureCompetition.PencilSelection.GuardedTrial.parameters

-- RationalBasis.lean
#print axioms StructureCompetition.PencilSelection.TrialRows.recovered
#print axioms StructureCompetition.PencilSelection.TrialRows.retract
#print axioms StructureCompetition.PencilSelection.recovered_basis
#print axioms StructureCompetition.PencilSelection.prefixRetraction_bound
#print axioms StructureCompetition.PencilSelection.Pivotal.retraction_rule

-- RationalPath.lean
#print axioms StructureCompetition.PencilSelection.rat_const
#print axioms StructureCompetition.PencilSelection.rat_id
#print axioms StructureCompetition.PencilSelection.RationalAtOne.congr
#print axioms StructureCompetition.PencilSelection.RationalAtOne.add
#print axioms StructureCompetition.PencilSelection.RationalAtOne.mul
#print axioms StructureCompetition.PencilSelection.RationalAtOne.inv
#print axioms StructureCompetition.PencilSelection.rat_sum
#print axioms StructureCompetition.PencilSelection.eventually_nonzero_poly
#print axioms StructureCompetition.PencilSelection.RationalAtOne.nonzero

-- RationalResidues.lean
#print axioms StructureCompetition.PencilSelection.TrialRows.read
#print axioms StructureCompetition.PencilSelection.OddRule.divide
#print axioms StructureCompetition.PencilSelection.OddRule.residue
#print axioms StructureCompetition.PencilSelection.GuardedTrial.det

-- RationalRows.lean
#print axioms StructureCompetition.PencilSelection.TrialScalar.smooth
#print axioms StructureCompetition.PencilSelection.TrialScalar.congr
#print axioms StructureCompetition.PencilSelection.TrialScalar.neg
#print axioms StructureCompetition.PencilSelection.TrialScalar.sub
#print axioms StructureCompetition.PencilSelection.TrialScalar.div
#print axioms StructureCompetition.PencilSelection.TrialScalar.div_const
#print axioms StructureCompetition.PencilSelection.TrialScalar.pow
#print axioms StructureCompetition.PencilSelection.trial_sum
#print axioms StructureCompetition.PencilSelection.trial_const
#print axioms StructureCompetition.PencilSelection.TrialRows.add
#print axioms StructureCompetition.PencilSelection.TrialRows.sub
#print axioms StructureCompetition.PencilSelection.TrialRows.mul
#print axioms StructureCompetition.PencilSelection.TrialRows.scale

-- RationalTrial.lean
#print axioms StructureCompetition.PencilSelection.trial_upper
#print axioms StructureCompetition.PencilSelection.trial_lower
#print axioms StructureCompetition.PencilSelection.unpack_cap
#print axioms StructureCompetition.PencilSelection.TrialRows.taylor
#print axioms StructureCompetition.PencilSelection.TrialRows.monic
#print axioms StructureCompetition.PencilSelection.TrialRows.erase
#print axioms StructureCompetition.PencilSelection.Pivotal.shift_rule
#print axioms StructureCompetition.PencilSelection.Pivotal.first_rule
#print axioms StructureCompetition.PencilSelection.erase_cap
#print axioms StructureCompetition.PencilSelection.Pivotal.second_rule
#print axioms StructureCompetition.PencilSelection.Pivotal.product_rule

-- RawPencil.lean
#print axioms StructureCompetition.PencilSelection.recover_monic
#print axioms StructureCompetition.PencilSelection.RawPencil.degree_first
#print axioms StructureCompetition.PencilSelection.RawPencil.degree_second
#print axioms StructureCompetition.PencilSelection.RawPencil.erase
#print axioms StructureCompetition.PencilSelection.RawPencil.pivots
#print axioms StructureCompetition.PencilSelection.RawPencil.shift
#print axioms StructureCompetition.PencilSelection.RawPencil.normalized
#print axioms StructureCompetition.PencilSelection.RawPencil.readout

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

-- ReadingLimits.lean
#print axioms StructureCompetition.PencilSelection.continuous_matrixOfReadings
#print axioms StructureCompetition.PencilSelection.AlongScans.measures
#print axioms StructureCompetition.PencilSelection.AlongScans.state
#print axioms StructureCompetition.PencilSelection.firstTest_state
#print axioms StructureCompetition.PencilSelection.lastTest_state
#print axioms StructureCompetition.PencilSelection.sample_state
#print axioms StructureCompetition.PencilSelection.AlongScans.persist
#print axioms StructureCompetition.PencilSelection.AlongScans.pass

-- ReadingState.lean
#print axioms StructureCompetition.PencilSelection.continuous_firstTest
#print axioms StructureCompetition.PencilSelection.continuous_lastTest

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

-- RecordedColumns.lean
#print axioms StructureCompetition.PencilSelection.incl_record
#print axioms StructureCompetition.PencilSelection.record_known
#print axioms StructureCompetition.PencilSelection.record_size
#print axioms StructureCompetition.PencilSelection.Recorded.mono
#print axioms StructureCompetition.PencilSelection.known_sum
#print axioms StructureCompetition.PencilSelection.Recorded.project
#print axioms StructureCompetition.PencilSelection.Recorded.recover
#print axioms StructureCompetition.PencilSelection.Recorded.operand
#print axioms StructureCompetition.PencilSelection.Recorded.product
#print axioms StructureCompetition.PencilSelection.Recorded.finish

-- RecordedScalars.lean
#print axioms StructureCompetition.PencilSelection.scalars_mono
#print axioms StructureCompetition.PencilSelection.scalar_recorded
#print axioms StructureCompetition.PencilSelection.scalar_algebraic
#print axioms StructureCompetition.PencilSelection.forty_five_parameters
#print axioms StructureCompetition.PencilSelection.Known.mono
#print axioms StructureCompetition.PencilSelection.Known.add
#print axioms StructureCompetition.PencilSelection.Known.sub
#print axioms StructureCompetition.PencilSelection.Known.scale
#print axioms StructureCompetition.PencilSelection.Known.monic
#print axioms StructureCompetition.PencilSelection.Known.mul
#print axioms StructureCompetition.PencilSelection.known_X_pow

-- RecoveredClosure.lean
#print axioms StructureCompetition.PencilSelection.projector_limit_mem
#print axioms StructureCompetition.PencilSelection.projector_limit_prefix
#print axioms StructureCompetition.PencilSelection.ordinary_forces_closure

-- RecoveredSpace.lean
#print axioms StructureCompetition.PencilSelection.recovered_weak
#print axioms StructureCompetition.PencilSelection.recovered_shift
#print axioms StructureCompetition.PencilSelection.SixPair.recovery
#print axioms StructureCompetition.PencilSelection.FastFour.program
#print axioms StructureCompetition.PencilSelection.SixPair.program
#print axioms StructureCompetition.PencilSelection.OrdinaryPair.joint

-- RecoveryLimit.lean
#print axioms StructureCompetition.PencilSelection.recovery_limits
#print axioms StructureCompetition.PencilSelection.recovered_basis_limits

-- RecoveryRows.lean
#print axioms StructureCompetition.PencilSelection.reversed_index
#print axioms StructureCompetition.PencilSelection.ReducedBasis.seventh
#print axioms StructureCompetition.PencilSelection.ReducedBasis.eleventh
#print axioms StructureCompetition.PencilSelection.ReducedBasis.tt_22
#print axioms StructureCompetition.PencilSelection.ReducedBasis.tt_21
#print axioms StructureCompetition.PencilSelection.ReducedBasis.tt_20
#print axioms StructureCompetition.PencilSelection.ReducedBasis.tt_19
#print axioms StructureCompetition.PencilSelection.ReducedBasis.tt_18
#print axioms StructureCompetition.PencilSelection.ReducedBasis.tt_17
#print axioms StructureCompetition.PencilSelection.ReducedBasis.tt_15
#print axioms StructureCompetition.PencilSelection.ReducedBasis.th_20
#print axioms StructureCompetition.PencilSelection.ReducedBasis.th_19
#print axioms StructureCompetition.PencilSelection.ReducedBasis.th_18
#print axioms StructureCompetition.PencilSelection.ReducedBasis.th_17
#print axioms StructureCompetition.PencilSelection.ReducedBasis.th_15

-- ReducedBasis.lean
#print axioms StructureCompetition.PencilSelection.clearEarly_mem
#print axioms StructureCompetition.PencilSelection.clearEarly_cleared
#print axioms StructureCompetition.PencilSelection.clearEarly_coeff
#print axioms StructureCompetition.PencilSelection.clearEarly_aligned
#print axioms StructureCompetition.PencilSelection.reduce_basis

-- ReducedPair.lean
#print axioms StructureCompetition.PencilSelection.monicAt_coeff
#print axioms StructureCompetition.PencilSelection.monicAt_degree
#print axioms StructureCompetition.PencilSelection.highStrip_drop
#print axioms StructureCompetition.PencilSelection.SixPair.drop
#print axioms StructureCompetition.PencilSelection.eraseHead_coefficient
#print axioms StructureCompetition.PencilSelection.SixPair.reduce
#print axioms StructureCompetition.PencilSelection.reduced_pair

-- ReferenceReadings.lean
#print axioms StructureCompetition.PencilSelection.Scans.base_cols
#print axioms StructureCompetition.PencilSelection.Scans.base_old
#print axioms StructureCompetition.PencilSelection.Scans.base_square
#print axioms StructureCompetition.PencilSelection.Scans.base_gauge
#print axioms StructureCompetition.PencilSelection.Scans.member
#print axioms StructureCompetition.PencilSelection.Scans.head
#print axioms StructureCompetition.PencilSelection.Scans.lower

-- Repair.lean
#print axioms StructureCompetition.PencilSelection.input_polar
#print axioms StructureCompetition.PencilSelection.four_low
#print axioms StructureCompetition.PencilSelection.discrepancy
#print axioms StructureCompetition.PencilSelection.difference_square
#print axioms StructureCompetition.PencilSelection.four_remove
#print axioms StructureCompetition.PencilSelection.repaired

-- RepeatedDrop.lean
#print axioms StructureCompetition.PencilSelection.GateRows.drop_square
#print axioms StructureCompetition.PencilSelection.GateRows.drop_test

-- ResidueLimit.lean
#print axioms StructureCompetition.PencilSelection.CoeffLimit.read
#print axioms StructureCompetition.PencilSelection.OddLimit.divide
#print axioms StructureCompetition.PencilSelection.OddLimit.residue

-- Residues.lean
#print axioms StructureCompetition.PencilSelection.OddRows.divide_shift
#print axioms StructureCompetition.PencilSelection.HalfRows.root_shift
#print axioms StructureCompetition.PencilSelection.HalfRows.restriction

-- ResponseBound.lean
#print axioms StructureCompetition.PencilSelection.response_dist
#print axioms StructureCompetition.PencilSelection.response_norm
#print axioms StructureCompetition.PencilSelection.ComparisonCost.mono

-- ResponseGraph.lean
#print axioms StructureCompetition.PencilSelection.smap_finite
#print axioms StructureCompetition.PencilSelection.smap_response
#print axioms StructureCompetition.PencilSelection.semi_response_norm
#print axioms StructureCompetition.PencilSelection.SMap.norm_response_le

-- ResponseSmooth.lean
#print axioms StructureCompetition.PencilSelection.TrialRows.coefficients
#print axioms StructureCompetition.PencilSelection.Pivotal.smooth
#print axioms StructureCompetition.PencilSelection.Pivotal.nearby
#print axioms StructureCompetition.PencilSelection.TrialRows.limit

-- RestoredData.lean
#print axioms StructureCompetition.PencilSelection.restored_parameters
#print axioms StructureCompetition.PencilSelection.bounded_tail
#print axioms StructureCompetition.PencilSelection.TailData.seed_analytic

-- RootChecks.lean
#print axioms StructureCompetition.PencilSelection.position_checked
#print axioms StructureCompetition.PencilSelection.regularEnd_of_tests
#print axioms StructureCompetition.PencilSelection.seed_root_pair

-- RootWindows.lean
#print axioms StructureCompetition.PencilSelection.endpoint_checked
#print axioms StructureCompetition.PencilSelection.seed_brackets

-- RowTable.lean
#print axioms StructureCompetition.PencilSelection.Table.push_space
#print axioms StructureCompetition.PencilSelection.Table.base_le
#print axioms StructureCompetition.PencilSelection.Table.col_mem
#print axioms StructureCompetition.PencilSelection.adjust_apply
#print axioms StructureCompetition.PencilSelection.Table.reads.push
#print axioms StructureCompetition.PencilSelection.fitted_base
#print axioms StructureCompetition.PencilSelection.Fitted.push
#print axioms StructureCompetition.PencilSelection.Fitted.step

-- SampleAccuracy.lean
#print axioms StructureCompetition.PencilSelection.sampledDot_val
#print axioms StructureCompetition.PencilSelection.nearIdentity_bound
#print axioms StructureCompetition.PencilSelection.sameSample
#print axioms StructureCompetition.PencilSelection.SameBox.near
#print axioms StructureCompetition.PencilSelection.testTable_invertible

-- SampleEnclosure.lean
#print axioms StructureCompetition.PencilSelection.checkPrimary_val
#print axioms StructureCompetition.PencilSelection.checkSecondary_val
#print axioms StructureCompetition.PencilSelection.checkPower_val
#print axioms StructureCompetition.PencilSelection.scalar_mul
#print axioms StructureCompetition.PencilSelection.checkSample_val

-- SampleFormulas.lean
#print axioms StructureCompetition.PencilSelection.product_pass
#print axioms StructureCompetition.PencilSelection.primary_eval
#print axioms StructureCompetition.PencilSelection.secondary_eval
#print axioms StructureCompetition.PencilSelection.FullTrace.zero
#print axioms StructureCompetition.PencilSelection.primary_degree
#print axioms StructureCompetition.PencilSelection.secondary_degree

-- SampleInverse.lean
#print axioms StructureCompetition.PencilSelection.sample_identity
#print axioms StructureCompetition.PencilSelection.sample_unique
#print axioms StructureCompetition.PencilSelection.ten_invertible

-- ScaledChart.lean
#print axioms StructureCompetition.PencilSelection.scaled_u
#print axioms StructureCompetition.PencilSelection.scaled_v
#print axioms StructureCompetition.PencilSelection.scaled_top
#print axioms StructureCompetition.PencilSelection.scaled_fiber
#print axioms StructureCompetition.PencilSelection.scaled_displacement

-- ScaledFlag.lean
#print axioms StructureCompetition.PencilSelection.common_approach_grass
#print axioms StructureCompetition.PencilSelection.flag_after_dilation
#print axioms StructureCompetition.PencilSelection.IsolatedPair.scaled_flag

-- ScaledGuards.lean
#print axioms StructureCompetition.PencilSelection.WeakRecipe.scaled_chi
#print axioms StructureCompetition.PencilSelection.WeakRecipe.scaled_minor
#print axioms StructureCompetition.PencilSelection.WeakRecipe.guards

-- ScaledHole.lean
#print axioms StructureCompetition.PencilSelection.unzoom
#print axioms StructureCompetition.PencilSelection.rescaled_hole
#print axioms StructureCompetition.PencilSelection.radius_by_degree

-- ScaledInfinity.lean
#print axioms StructureCompetition.PencilSelection.scaled_eta
#print axioms StructureCompetition.PencilSelection.scaled_k
#print axioms StructureCompetition.PencilSelection.scaled_parallel
#print axioms StructureCompetition.PencilSelection.scaled_lambda
#print axioms StructureCompetition.PencilSelection.GoodInfinity.scaled

-- ScaledOdd.lean
#print axioms StructureCompetition.PencilSelection.scaledOdd_div
#print axioms StructureCompetition.PencilSelection.scaledOdd_root
#print axioms StructureCompetition.PencilSelection.scaledHalf_squared
#print axioms StructureCompetition.PencilSelection.scaledOdd_residue
#print axioms StructureCompetition.PencilSelection.scaledOdd_slope
#print axioms StructureCompetition.PencilSelection.dilate_odd

-- ScaledPrefix.lean
#print axioms StructureCompetition.PencilSelection.scaled_residue
#print axioms StructureCompetition.PencilSelection.scaled_quartic
#print axioms StructureCompetition.PencilSelection.scaled_octic
#print axioms StructureCompetition.PencilSelection.scaled_twelve
#print axioms StructureCompetition.PencilSelection.scaled_column
#print axioms StructureCompetition.PencilSelection.scaled_early
#print axioms StructureCompetition.PencilSelection.scaled_U
#print axioms StructureCompetition.PencilSelection.scaled_V

-- ScaledRatio.lean
#print axioms StructureCompetition.PencilSelection.dilate_drop
#print axioms StructureCompetition.PencilSelection.WeakRecipe.ratio
#print axioms StructureCompetition.PencilSelection.RatioScales.alpha
#print axioms StructureCompetition.PencilSelection.RatioScales.beta
#print axioms StructureCompetition.PencilSelection.RatioScales.paired

-- ScaledRealization.lean
#print axioms StructureCompetition.PencilSelection.squareAt.scaled
#print axioms StructureCompetition.PencilSelection.Realizes.scaled
#print axioms StructureCompetition.PencilSelection.RootPair.distinct
#print axioms StructureCompetition.PencilSelection.RootPair.different_ratio
#print axioms StructureCompetition.PencilSelection.EndTests.scaled
#print axioms StructureCompetition.PencilSelection.seed_end_tests

-- ScaledRoots.lean
#print axioms StructureCompetition.PencilSelection.scaled_mass
#print axioms StructureCompetition.PencilSelection.scaled_det
#print axioms StructureCompetition.PencilSelection.scaled_alpha
#print axioms StructureCompetition.PencilSelection.scaled_nu
#print axioms StructureCompetition.PencilSelection.scaled_last
#print axioms StructureCompetition.PencilSelection.GoodRoot.scaled

-- ScaledRows.lean
#print axioms StructureCompetition.PencilSelection.dilate_sub
#print axioms StructureCompetition.PencilSelection.dilate_four
#print axioms StructureCompetition.PencilSelection.dilate_X
#print axioms StructureCompetition.PencilSelection.dilate_rows
#print axioms StructureCompetition.PencilSelection.dilate_twelve_square

-- ScaledWeak.lean
#print axioms StructureCompetition.PencilSelection.scaled_weakLower
#print axioms StructureCompetition.PencilSelection.scaled_weakUpper
#print axioms StructureCompetition.PencilSelection.WeakRecipe.scale
#print axioms StructureCompetition.PencilSelection.centered44.scale
#print axioms StructureCompetition.PencilSelection.centered44.restore

-- SeedChart.lean
#print axioms StructureCompetition.PencilSelection.seedOperand_eq
#print axioms StructureCompetition.PencilSelection.addQuad_eq
#print axioms StructureCompetition.PencilSelection.upper_reading
#print axioms StructureCompetition.PencilSelection.seed_realizes
#print axioms StructureCompetition.PencilSelection.seedA_monic
#print axioms StructureCompetition.PencilSelection.seedA_mark

-- SeedFamily.lean
#print axioms StructureCompetition.PencilSelection.seedGood.head
#print axioms StructureCompetition.PencilSelection.seedGood.second
#print axioms StructureCompetition.PencilSelection.seedGood.first
#print axioms StructureCompetition.PencilSelection.seedGood.family
#print axioms StructureCompetition.PencilSelection.seedGood.map
#print axioms StructureCompetition.PencilSelection.seedU_mem
#print axioms StructureCompetition.PencilSelection.seedV_mem
#print axioms StructureCompetition.PencilSelection.seedLow_le

-- SeedInfinity.lean
#print axioms StructureCompetition.PencilSelection.CheckedChart.eta_val
#print axioms StructureCompetition.PencilSelection.CheckedChart.lam_val
#print axioms StructureCompetition.PencilSelection.infinity_checked
#print axioms StructureCompetition.PencilSelection.seed_infinity
#print axioms StructureCompetition.PencilSelection.seed_discriminant

-- SeedInverse.lean
#print axioms StructureCompetition.PencilSelection.analytic_scalar_test
#print axioms StructureCompetition.PencilSelection.seed_analytic
#print axioms StructureCompetition.PencilSelection.seed_regular
#print axioms StructureCompetition.PencilSelection.seedSolve_left
#print axioms StructureCompetition.PencilSelection.seedSolve_analytic
#print axioms StructureCompetition.PencilSelection.monomial_inverse

-- SeedPrefix.lean
#print axioms StructureCompetition.PencilSelection.seedGood.quartic
#print axioms StructureCompetition.PencilSelection.seedGood.octic
#print axioms StructureCompetition.PencilSelection.seedGood.twelve
#print axioms StructureCompetition.PencilSelection.seedGood.upper
#print axioms StructureCompetition.PencilSelection.seedGood.old
#print axioms StructureCompetition.PencilSelection.seedGood.small

-- SeedRegular.lean
#print axioms StructureCompetition.PencilSelection.targetRadius_pos
#print axioms StructureCompetition.PencilSelection.SeedSystem.hits
#print axioms StructureCompetition.PencilSelection.SeedSystem.one_to_one
#print axioms StructureCompetition.PencilSelection.SeedSystem.derivative
#print axioms StructureCompetition.PencilSelection.SeedSystem.regular

-- SeedResidue.lean
#print axioms StructureCompetition.PencilSelection.seed_signs
#print axioms StructureCompetition.PencilSelection.box_close
#print axioms StructureCompetition.PencilSelection.box_positive
#print axioms StructureCompetition.PencilSelection.box_negative
#print axioms StructureCompetition.PencilSelection.seed_residue

-- SelectedPlane.lean
#print axioms StructureCompetition.PencilSelection.TailData.selected
#print axioms StructureCompetition.PencilSelection.selected_tail
#print axioms StructureCompetition.PencilSelection.select_plane
#print axioms StructureCompetition.PencilSelection.SelectedPlane.pairs
#print axioms StructureCompetition.PencilSelection.SelectedPlane.direction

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

-- SelectionTheorem.lean
#print axioms StructureCompetition.PencilSelection.SelectedPlane.penalty
#print axioms StructureCompetition.PencilSelection.SelectedPlane.all_norms
#print axioms StructureCompetition.PencilSelection.SelectedPlane.uniform
#print axioms StructureCompetition.PencilSelection.pencil_selection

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

-- SerialForm.lean
#print axioms StructureCompetition.PencilSelection.replace_column
#print axioms StructureCompetition.PencilSelection.serial_factor
#print axioms StructureCompetition.PencilSelection.SixPair.fifth_swap
#print axioms StructureCompetition.PencilSelection.serial_expansion
#print axioms StructureCompetition.PencilSelection.SixPair.serial_form

-- SerialPair.lean
#print axioms StructureCompetition.PencilSelection.FastFour.quartic
#print axioms StructureCompetition.PencilSelection.SixPair.dependence
#print axioms StructureCompetition.PencilSelection.SixPair.direct_shape
#print axioms StructureCompetition.PencilSelection.SixPair.cases

-- SevenExceptions.lean
#print axioms StructureCompetition.PencilSelection.independent_guarded
#print axioms StructureCompetition.PencilSelection.missed_thin
#print axioms StructureCompetition.PencilSelection.bad_polynomial
#print axioms StructureCompetition.PencilSelection.bad_null
#print axioms StructureCompetition.PencilSelection.bad_closed
#print axioms StructureCompetition.PencilSelection.bad_smul
#print axioms StructureCompetition.PencilSelection.covered_seven

-- SevenFlag.lean
#print axioms StructureCompetition.PencilSelection.independent_flag
#print axioms StructureCompetition.PencilSelection.GateHistory.ordinary
#print axioms StructureCompetition.PencilSelection.independent_ordinary
#print axioms StructureCompetition.PencilSelection.independent_seven
#print axioms StructureCompetition.PencilSelection.full_zero_iff_chart
#print axioms StructureCompetition.PencilSelection.full_penalty
#print axioms StructureCompetition.PencilSelection.full_residual_price
#print axioms StructureCompetition.PencilSelection.full_single_price

-- SevenImage.lean
#print axioms StructureCompetition.PencilSelection.target_rows
#print axioms StructureCompetition.PencilSelection.target_coeff
#print axioms StructureCompetition.PencilSelection.seven_injective
#print axioms StructureCompetition.PencilSelection.allTargets_iff
#print axioms StructureCompetition.PencilSelection.semi_allTargets
#print axioms StructureCompetition.PencilSelection.full_zero_ae

-- SevenProjection.lean
#print axioms StructureCompetition.PencilSelection.term_test
#print axioms StructureCompetition.PencilSelection.convolution_test
#print axioms StructureCompetition.PencilSelection.semi_combines
#print axioms StructureCompetition.PencilSelection.semi_readable

-- SevenReduction.lean
#print axioms StructureCompetition.PencilSelection.allSeven_smul
#print axioms StructureCompetition.PencilSelection.allSeven_subspace
#print axioms StructureCompetition.PencilSelection.allSeven_nonempty
#print axioms StructureCompetition.PencilSelection.full_dense_iff
#print axioms StructureCompetition.PencilSelection.ExceptionalCover.transfer
#print axioms StructureCompetition.PencilSelection.ExceptionalCover.price_iff

-- SevenWindow.lean
#print axioms StructureCompetition.PencilSelection.pack_convolution
#print axioms StructureCompetition.PencilSelection.readable_zero
#print axioms StructureCompetition.PencilSelection.readable_succ

-- SexticRows.lean
#print axioms StructureCompetition.PencilSelection.seedShort_poly
#print axioms StructureCompetition.PencilSelection.Sextic.expand
#print axioms StructureCompetition.PencilSelection.Sextic.old_mem
#print axioms StructureCompetition.PencilSelection.Prefix.drop_identity

-- SharedGuard.lean
#print axioms StructureCompetition.PencilSelection.shared_parameters
#print axioms StructureCompetition.PencilSelection.shared_residues
#print axioms StructureCompetition.PencilSelection.shared_mixed
#print axioms StructureCompetition.PencilSelection.shared_guards

-- SharedPair.lean
#print axioms StructureCompetition.PencilSelection.six_window
#print axioms StructureCompetition.PencilSelection.shared_no_grass
#print axioms StructureCompetition.PencilSelection.shared_pair_dichotomy
#print axioms StructureCompetition.PencilSelection.shared_pair_positive

-- SharedRows.lean
#print axioms StructureCompetition.PencilSelection.shared_standard
#print axioms StructureCompetition.PencilSelection.shared_first_expansion
#print axioms StructureCompetition.PencilSelection.shared_second_expansion
#print axioms StructureCompetition.PencilSelection.shared_first_rows
#print axioms StructureCompetition.PencilSelection.shared_second_rows
#print axioms StructureCompetition.PencilSelection.shared_quotient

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

-- SixPair.lean
#print axioms StructureCompetition.PencilSelection.pair_trace
#print axioms StructureCompetition.PencilSelection.SixPair.high
#print axioms StructureCompetition.PencilSelection.SixPair.sums
#print axioms StructureCompetition.PencilSelection.SixPair.fifth_shape
#print axioms StructureCompetition.PencilSelection.SixPair.member
#print axioms StructureCompetition.PencilSelection.SixPair.not_in_five
#print axioms StructureCompetition.PencilSelection.SixPair.positive

-- SixRows.lean
#print axioms StructureCompetition.PencilSelection.square_early
#print axioms StructureCompetition.PencilSelection.H_cubic
#print axioms StructureCompetition.PencilSelection.H_low
#print axioms StructureCompetition.PencilSelection.square_six
#print axioms StructureCompetition.PencilSelection.square_six_mul

-- SixteenDirect.lean
#print axioms StructureCompetition.PencilSelection.SixteenModel.lower
#print axioms StructureCompetition.PencilSelection.SixteenModel.upper
#print axioms StructureCompetition.PencilSelection.SixteenModel.decompose
#print axioms StructureCompetition.PencilSelection.SixteenModel.low_factor
#print axioms StructureCompetition.PencilSelection.SixteenModel.product
#print axioms StructureCompetition.PencilSelection.SixPair.over
#print axioms StructureCompetition.PencilSelection.over_decompose
#print axioms StructureCompetition.PencilSelection.multiplier_low
#print axioms StructureCompetition.PencilSelection.SixteenModel.direct_pair

-- SixteenModel.lean
#print axioms StructureCompetition.PencilSelection.MonicBlock.degree
#print axioms StructureCompetition.PencilSelection.MonicBlock.next
#print axioms StructureCompetition.PencilSelection.MonicBlock.monic
#print axioms StructureCompetition.PencilSelection.monicAt_product
#print axioms StructureCompetition.PencilSelection.FastFour.mean_octic

-- Sixth.lean
#print axioms StructureCompetition.PencilSelection.Removes.keeps_old
#print axioms StructureCompetition.PencilSelection.Removes.reduces
#print axioms StructureCompetition.PencilSelection.Removes.project_product
#print axioms StructureCompetition.PencilSelection.sixth_impossible

-- SmallSerial.lean
#print axioms StructureCompetition.PencilSelection.monic_quotient_small
#print axioms StructureCompetition.PencilSelection.serial_A_zero
#print axioms StructureCompetition.PencilSelection.SixPair.small_serial
#print axioms StructureCompetition.PencilSelection.CoeffLimit.ratioAt_tendsto

-- SphericalBound.lean
#print axioms StructureCompetition.PencilSelection.full_cost_continuous
#print axioms StructureCompetition.PencilSelection.marked_cost_continuous
#print axioms StructureCompetition.PencilSelection.full_greatest
#print axioms StructureCompetition.PencilSelection.chart_greatest
#print axioms StructureCompetition.PencilSelection.full_error_nonneg
#print axioms StructureCompetition.PencilSelection.full_error_le_chart
#print axioms StructureCompetition.PencilSelection.chart_error_le_one
#print axioms StructureCompetition.PencilSelection.price_ae_bound
#print axioms StructureCompetition.PencilSelection.marked_le_worst
#print axioms StructureCompetition.PencilSelection.worst_le
#print axioms StructureCompetition.PencilSelection.spherical_bounds
#print axioms StructureCompetition.PencilSelection.seven_le_penalty
#print axioms StructureCompetition.PencilSelection.zero_price_implies_full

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

-- SquareExpansion.lean
#print axioms StructureCompetition.PencilSelection.previous_lt
#print axioms StructureCompetition.PencilSelection.GateRows.column
#print axioms StructureCompetition.PencilSelection.SameRow.top
#print axioms StructureCompetition.PencilSelection.SameRow.difference
#print axioms StructureCompetition.PencilSelection.SameRow.product_degree
#print axioms StructureCompetition.PencilSelection.GateRows.repeated

-- SquareRows.lean
#print axioms StructureCompetition.PencilSelection.MonicBlock.square
#print axioms StructureCompetition.PencilSelection.MonicBlock.read_square
#print axioms StructureCompetition.PencilSelection.MonicBlock.read_quartic

-- SquareStrip.lean
#print axioms StructureCompetition.PencilSelection.ReducedBasis.low_space
#print axioms StructureCompetition.PencilSelection.ReducedBasis.cross
#print axioms StructureCompetition.PencilSelection.ReducedBasis.square
#print axioms StructureCompetition.PencilSelection.ReducedBasis.hdeg
#print axioms StructureCompetition.PencilSelection.ReducedBasis.tdeg
#print axioms StructureCompetition.PencilSelection.ReducedBasis.columns
#print axioms StructureCompetition.PencilSelection.ReducedBasis.shape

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

-- TailExclusion.lean
#print axioms StructureCompetition.PencilSelection.head_plane_le
#print axioms StructureCompetition.PencilSelection.TailData.dimension
#print axioms StructureCompetition.PencilSelection.TailData.no_flag
#print axioms StructureCompetition.PencilSelection.TailData.no_grass
#print axioms StructureCompetition.PencilSelection.TailData.common
#print axioms StructureCompetition.PencilSelection.TailData.pairs
#print axioms StructureCompetition.PencilSelection.TailData.positive

-- TailGuards.lean
#print axioms StructureCompetition.PencilSelection.TailData.guards
#print axioms StructureCompetition.PencilSelection.normalized_target
#print axioms StructureCompetition.PencilSelection.TailData.raw_mark
#print axioms StructureCompetition.PencilSelection.TailData.raw_value
#print axioms StructureCompetition.PencilSelection.exact_weak_target

-- TailParameter.lean
#print axioms StructureCompetition.PencilSelection.scaledData_coeff
#print axioms StructureCompetition.PencilSelection.scaledData_zero
#print axioms StructureCompetition.PencilSelection.scaledData_bound
#print axioms StructureCompetition.PencilSelection.scaledData_smooth
#print axioms StructureCompetition.PencilSelection.scaledSeed_regular
#print axioms StructureCompetition.PencilSelection.scaledSeed_zero
#print axioms StructureCompetition.PencilSelection.tailScale_pos
#print axioms StructureCompetition.PencilSelection.tailScale_large
#print axioms StructureCompetition.PencilSelection.tailScale_analytic
#print axioms StructureCompetition.PencilSelection.tail_small

-- TallPeak.lean
#print axioms StructureCompetition.PencilSelection.GateRows.two_levels
#print axioms StructureCompetition.PencilSelection.TwoLevels.lower
#print axioms StructureCompetition.PencilSelection.first_peak
#print axioms StructureCompetition.PencilSelection.peak_witness
#print axioms StructureCompetition.PencilSelection.GateRows.peak

-- TargetPenalty.lean
#print axioms StructureCompetition.PencilSelection.target_nontrivial
#print axioms StructureCompetition.PencilSelection.angle_nonzero
#print axioms StructureCompetition.PencilSelection.directions_nonempty
#print axioms StructureCompetition.PencilSelection.vector_norm
#print axioms StructureCompetition.PencilSelection.vector_continuous
#print axioms StructureCompetition.PencilSelection.markedCost_norm
#print axioms StructureCompetition.PencilSelection.full_le_marked
#print axioms StructureCompetition.PencilSelection.fixed_lower
#print axioms StructureCompetition.PencilSelection.fixed_bdd
#print axioms StructureCompetition.PencilSelection.fixed_upper
#print axioms StructureCompetition.PencilSelection.fixed_nonneg

-- TargetPencil.lean
#print axioms StructureCompetition.PencilSelection.TailData.chosen
#print axioms StructureCompetition.PencilSelection.ChosenPencil.six
#print axioms StructureCompetition.PencilSelection.ChosenPencil.seven
#print axioms StructureCompetition.PencilSelection.chosen_pencil

-- TenRows.lean
#print axioms StructureCompetition.PencilSelection.BasisData.decode_encode
#print axioms StructureCompetition.PencilSelection.TenRows.encode_decode

-- TenSamples.lean
#print axioms StructureCompetition.PencilSelection.sampleAt_eq
#print axioms StructureCompetition.PencilSelection.sampleAt_injective
#print axioms StructureCompetition.PencilSelection.sampleAt_ne
#print axioms StructureCompetition.PencilSelection.testNodes_card
#print axioms StructureCompetition.PencilSelection.testNodes_unique
#print axioms StructureCompetition.PencilSelection.sample_degree
#print axioms StructureCompetition.PencilSelection.sample_zero

-- TenWeights.lean
#print axioms StructureCompetition.PencilSelection.rank_checked
#print axioms StructureCompetition.PencilSelection.free_end_checked
#print axioms StructureCompetition.PencilSelection.seed_distinct

-- TestCoordinates.lean
#print axioms StructureCompetition.PencilSelection.test_eval_continuous
#print axioms StructureCompetition.PencilSelection.test_spot
#print axioms StructureCompetition.PencilSelection.test_patch

-- TestHole.lean
#print axioms StructureCompetition.PencilSelection.TestHole.shrink
#print axioms StructureCompetition.PencilSelection.test_sphere_holes
#print axioms StructureCompetition.PencilSelection.test_holes

-- TestSpace.lean
#print axioms StructureCompetition.PencilSelection.test_finite
#print axioms StructureCompetition.PencilSelection.affine_constant
#print axioms StructureCompetition.PencilSelection.test_mono
#print axioms StructureCompetition.PencilSelection.test_product
#print axioms StructureCompetition.PencilSelection.finite_test
#print axioms StructureCompetition.PencilSelection.test_poly
#print axioms StructureCompetition.PencilSelection.test_rescale

-- ThinPolynomial.lean
#print axioms StructureCompetition.PencilSelection.sign_near
#print axioms StructureCompetition.PencilSelection.sign_product
#print axioms StructureCompetition.PencilSelection.thin_zero

-- ThirdRelation.lean
#print axioms StructureCompetition.PencilSelection.threeSides_zero
#print axioms StructureCompetition.PencilSelection.lastSide_zero
#print axioms StructureCompetition.PencilSelection.cubicTest_zero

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

-- TrialEstimate.lean
#print axioms StructureCompetition.PencilSelection.genuine_ordinary
#print axioms StructureCompetition.PencilSelection.ordinary_nonempty
#print axioms StructureCompetition.PencilSelection.zero_near_ordinary
#print axioms StructureCompetition.PencilSelection.ordinary_dist_zero
#print axioms StructureCompetition.PencilSelection.usable_response
#print axioms StructureCompetition.PencilSelection.ComparisonCost.trial

-- TrialPair.lean
#print axioms StructureCompetition.PencilSelection.Pivotal.minor
#print axioms StructureCompetition.PencilSelection.Pivotal.standard
#print axioms StructureCompetition.PencilSelection.Pivotal.centered
#print axioms StructureCompetition.PencilSelection.RawPencil.usable
#print axioms StructureCompetition.PencilSelection.Joint24.trial
#print axioms StructureCompetition.PencilSelection.Pivotal.product
#print axioms StructureCompetition.PencilSelection.Joint24.ordinary_output

-- TrialSpace.lean
#print axioms StructureCompetition.PencilSelection.unpack_coefficients
#print axioms StructureCompetition.PencilSelection.coeff_unpack
#print axioms StructureCompetition.PencilSelection.upper_packed
#print axioms StructureCompetition.PencilSelection.lower_packed
#print axioms StructureCompetition.PencilSelection.response_eq
#print axioms StructureCompetition.PencilSelection.response_packed
#print axioms StructureCompetition.PencilSelection.RawPencil.response_value

-- TwoRules.lean
#print axioms StructureCompetition.PencilSelection.direction_bound
#print axioms StructureCompetition.PencilSelection.one_position_impossible
#print axioms StructureCompetition.PencilSelection.exactly_two_rules

-- UniformRows.lean
#print axioms StructureCompetition.PencilSelection.SameBox.add
#print axioms StructureCompetition.PencilSelection.SameBox.sub
#print axioms StructureCompetition.PencilSelection.SameBox.mul
#print axioms StructureCompetition.PencilSelection.sameBox_sum
#print axioms StructureCompetition.PencilSelection.sameBox_series
#print axioms StructureCompetition.PencilSelection.commonLaurent_val
#print axioms StructureCompetition.PencilSelection.commonMinor_val

-- Unique.lean
#print axioms StructureCompetition.PencilSelection.Reads.pivot_zero
#print axioms StructureCompetition.PencilSelection.scale_product
#print axioms StructureCompetition.PencilSelection.fifth_subset
#print axioms StructureCompetition.PencilSelection.Chosen.no_second

-- UniqueRules.lean
#print axioms StructureCompetition.PencilSelection.TailData.only_head
#print axioms StructureCompetition.PencilSelection.TailData.mark_value
#print axioms StructureCompetition.PencilSelection.TailData.only_mark
#print axioms StructureCompetition.PencilSelection.TailData.no_lower
#print axioms StructureCompetition.PencilSelection.TailData.no_rule
#print axioms StructureCompetition.PencilSelection.two_rules_required

-- UsableGraph.lean
#print axioms StructureCompetition.PencilSelection.TrialRows.degree_test
#print axioms StructureCompetition.PencilSelection.TrialRows.chi_rule
#print axioms StructureCompetition.PencilSelection.Pivotal.guards_iff
#print axioms StructureCompetition.PencilSelection.semi_pivotal
#print axioms StructureCompetition.PencilSelection.semi_strip
#print axioms StructureCompetition.PencilSelection.semi_usable

-- Vectors.lean
#print axioms StructureCompetition.PencilSelection.solve_pair
#print axioms StructureCompetition.PencilSelection.left_pair
#print axioms StructureCompetition.PencilSelection.right_pair
#print axioms StructureCompetition.PencilSelection.correct_mem
#print axioms StructureCompetition.PencilSelection.correct_scale
#print axioms StructureCompetition.PencilSelection.error_mem
#print axioms StructureCompetition.PencilSelection.error_formula

-- WeakDrops.lean
#print axioms StructureCompetition.PencilSelection.Prefix.octBlock
#print axioms StructureCompetition.PencilSelection.Prefix.lowBlock
#print axioms StructureCompetition.PencilSelection.Prefix.topBlock
#print axioms StructureCompetition.PencilSelection.Prefix.head_aligned
#print axioms StructureCompetition.PencilSelection.weak_head_F
#print axioms StructureCompetition.PencilSelection.weak_head_G
#print axioms StructureCompetition.PencilSelection.weak_drops
#print axioms StructureCompetition.PencilSelection.prefix_drops
#print axioms StructureCompetition.PencilSelection.weak_chi

-- WeakRecipe.lean
#print axioms StructureCompetition.PencilSelection.weakLower_eq
#print axioms StructureCompetition.PencilSelection.weakLower_square
#print axioms StructureCompetition.PencilSelection.weakLower_degree
#print axioms StructureCompetition.PencilSelection.WeakRecipe.second
#print axioms StructureCompetition.PencilSelection.WeakRecipe.square
#print axioms StructureCompetition.PencilSelection.WeakRecipe.standard
#print axioms StructureCompetition.PencilSelection.WeakRecipe.marked
