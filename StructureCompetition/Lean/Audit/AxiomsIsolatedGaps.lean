module

public import StructureCompetition.IsolatedGaps

-- Every public lemma and theorem in this chapter.

-- Active.lean
#print axioms StructureCompetition.IsolatedGaps.Rule.scale
#print axioms StructureCompetition.IsolatedGaps.Rule.at_zero
#print axioms StructureCompetition.IsolatedGaps.normSq_scale
#print axioms StructureCompetition.IsolatedGaps.normSq_row
#print axioms StructureCompetition.IsolatedGaps.normSq_eq
#print axioms StructureCompetition.IsolatedGaps.normSq_radius
#print axioms StructureCompetition.IsolatedGaps.pairSq_scale
#print axioms StructureCompetition.IsolatedGaps.pairSq_pos

-- ActiveRows.lean
#print axioms StructureCompetition.IsolatedGaps.clear_off
#print axioms StructureCompetition.IsolatedGaps.active_low
#print axioms StructureCompetition.IsolatedGaps.normalized_active
#print axioms StructureCompetition.IsolatedGaps.raw_active

-- Adjoin.lean
#print axioms StructureCompetition.IsolatedGaps.Base.block
#print axioms StructureCompetition.IsolatedGaps.Base.paired
#print axioms StructureCompetition.IsolatedGaps.Base.absorb
#print axioms StructureCompetition.IsolatedGaps.Base.from_gate
#print axioms StructureCompetition.IsolatedGaps.last_one
#print axioms StructureCompetition.IsolatedGaps.Base.extension
#print axioms StructureCompetition.IsolatedGaps.Form.realize

-- AffineField.lean
#print axioms StructureCompetition.IsolatedGaps.known_one
#print axioms StructureCompetition.IsolatedGaps.known_pow
#print axioms StructureCompetition.IsolatedGaps.known_comp
#print axioms StructureCompetition.IsolatedGaps.known_affine
#print axioms StructureCompetition.IsolatedGaps.field_dimension
#print axioms StructureCompetition.IsolatedGaps.affine_dependence
#print axioms StructureCompetition.IsolatedGaps.two_dependent

-- AllGates.lean
#print axioms StructureCompetition.IsolatedGaps.Full.mem
#print axioms StructureCompetition.IsolatedGaps.read_make
#print axioms StructureCompetition.IsolatedGaps.leading_degree
#print axioms StructureCompetition.IsolatedGaps.base_iff
#print axioms StructureCompetition.IsolatedGaps.added_thin
#print axioms StructureCompetition.IsolatedGaps.exact_all

-- AllLines.lean
#print axioms StructureCompetition.IsolatedGaps.slope_inc
#print axioms StructureCompetition.IsolatedGaps.head56_shift
#print axioms StructureCompetition.IsolatedGaps.extra_shifts
#print axioms StructureCompetition.IsolatedGaps.slope_line
#print axioms StructureCompetition.IsolatedGaps.all_lines

-- Allow.lean
#print axioms StructureCompetition.IsolatedGaps.basic_iff
#print axioms StructureCompetition.IsolatedGaps.allow_semi

-- Along.lean
#print axioms StructureCompetition.IsolatedGaps.prefix_constant
#print axioms StructureCompetition.IsolatedGaps.seed_variation
#print axioms StructureCompetition.IsolatedGaps.promote_line
#print axioms StructureCompetition.IsolatedGaps.quadratic_deriv
#print axioms StructureCompetition.IsolatedGaps.kernel_direction

-- Axes.lean
#print axioms StructureCompetition.IsolatedGaps.exposed_row
#print axioms StructureCompetition.IsolatedGaps.arbitrary_head
#print axioms StructureCompetition.IsolatedGaps.normalize_head
#print axioms StructureCompetition.IsolatedGaps.normalized_miss
#print axioms StructureCompetition.IsolatedGaps.scaled_miss
#print axioms StructureCompetition.IsolatedGaps.axis_full

-- BasisField.lean
#print axioms StructureCompetition.IsolatedGaps.Tracked.insert
#print axioms StructureCompetition.IsolatedGaps.tracked_early
#print axioms StructureCompetition.IsolatedGaps.track_old
#print axioms StructureCompetition.IsolatedGaps.track_last
#print axioms StructureCompetition.IsolatedGaps.Prepared.funded
#print axioms StructureCompetition.IsolatedGaps.six_cost

-- Bounded.lean
#print axioms StructureCompetition.IsolatedGaps.uniform_bound
#print axioms StructureCompetition.IsolatedGaps.active_degree
#print axioms StructureCompetition.IsolatedGaps.active_eq
#print axioms StructureCompetition.IsolatedGaps.pair_miss
#print axioms StructureCompetition.IsolatedGaps.bounded_miss

-- Canonical.lean
#print axioms StructureCompetition.IsolatedGaps.nonzero_lead
#print axioms StructureCompetition.IsolatedGaps.center_block
#print axioms StructureCompetition.IsolatedGaps.center_zero
#print axioms StructureCompetition.IsolatedGaps.canonical_head
#print axioms StructureCompetition.IsolatedGaps.fixed_center
#print axioms StructureCompetition.IsolatedGaps.fixed_third
#print axioms StructureCompetition.IsolatedGaps.fixed_canonical

-- Charge.lean
#print axioms StructureCompetition.IsolatedGaps.counted
#print axioms StructureCompetition.IsolatedGaps.first_normal
#print axioms StructureCompetition.IsolatedGaps.two_product_bound
#print axioms StructureCompetition.IsolatedGaps.unrestricted_two

-- CleanSlope.lean
#print axioms StructureCompetition.IsolatedGaps.slope_degree
#print axioms StructureCompetition.IsolatedGaps.low_rule
#print axioms StructureCompetition.IsolatedGaps.slope_bound4
#print axioms StructureCompetition.IsolatedGaps.slope_bound6
#print axioms StructureCompetition.IsolatedGaps.slope_bound7
#print axioms StructureCompetition.IsolatedGaps.slope_bound14
#print axioms StructureCompetition.IsolatedGaps.slope_bound21
#print axioms StructureCompetition.IsolatedGaps.slope_bound28
#print axioms StructureCompetition.IsolatedGaps.slope_rule

-- ClosedCone.lean
#print axioms StructureCompetition.IsolatedGaps.saturated_scale
#print axioms StructureCompetition.IsolatedGaps.after_scale
#print axioms StructureCompetition.IsolatedGaps.added_scale
#print axioms StructureCompetition.IsolatedGaps.total_scale
#print axioms StructureCompetition.IsolatedGaps.lower_zero
#print axioms StructureCompetition.IsolatedGaps.closure_scale
#print axioms StructureCompetition.IsolatedGaps.closure_interior

-- Combined.lean
#print axioms StructureCompetition.IsolatedGaps.joint_input
#print axioms StructureCompetition.IsolatedGaps.joint_closed_semi
#print axioms StructureCompetition.IsolatedGaps.included
#print axioms StructureCompetition.IsolatedGaps.joint_moving
#print axioms StructureCompetition.IsolatedGaps.joint_fixed
#print axioms StructureCompetition.IsolatedGaps.joint_true
#print axioms StructureCompetition.IsolatedGaps.joint_exact
#print axioms StructureCompetition.IsolatedGaps.joint_drop

-- Convex.lean
#print axioms StructureCompetition.IsolatedGaps.segment_avoids
#print axioms StructureCompetition.IsolatedGaps.Ruled.convex_component
#print axioms StructureCompetition.IsolatedGaps.convex_gaps
#print axioms StructureCompetition.IsolatedGaps.low_addition
#print axioms StructureCompetition.IsolatedGaps.low_closed

-- Coordinates.lean
#print axioms StructureCompetition.IsolatedGaps.make_get
#print axioms StructureCompetition.IsolatedGaps.make_high
#print axioms StructureCompetition.IsolatedGaps.make_height
#print axioms StructureCompetition.IsolatedGaps.make_inv
#print axioms StructureCompetition.IsolatedGaps.make_rows
#print axioms StructureCompetition.IsolatedGaps.encode_head
#print axioms StructureCompetition.IsolatedGaps.decode_encode
#print axioms StructureCompetition.IsolatedGaps.Head.encode_decode
#print axioms StructureCompetition.IsolatedGaps.make_rows_snd
#print axioms StructureCompetition.IsolatedGaps.encode_rows
#print axioms StructureCompetition.IsolatedGaps.fifth_poly

-- DataField.lean
#print axioms StructureCompetition.IsolatedGaps.code_known
#print axioms StructureCompetition.IsolatedGaps.third_known
#print axioms StructureCompetition.IsolatedGaps.known_X
#print axioms StructureCompetition.IsolatedGaps.chart_scalars
#print axioms StructureCompetition.IsolatedGaps.chart_known
#print axioms StructureCompetition.IsolatedGaps.header_known
#print axioms StructureCompetition.IsolatedGaps.data_field

-- Definable.lean
#print axioms StructureCompetition.IsolatedGaps.semi_base
#print axioms StructureCompetition.IsolatedGaps.semi_added
#print axioms StructureCompetition.IsolatedGaps.semi_total
#print axioms StructureCompetition.IsolatedGaps.semi_closed

-- Density.lean
#print axioms StructureCompetition.IsolatedGaps.leading_ae
#print axioms StructureCompetition.IsolatedGaps.total_dense
#print axioms StructureCompetition.IsolatedGaps.total_gap
#print axioms StructureCompetition.IsolatedGaps.single_level
#print axioms StructureCompetition.IsolatedGaps.other_exact

-- Derivative.lean
#print axioms StructureCompetition.IsolatedGaps.make_injective
#print axioms StructureCompetition.IsolatedGaps.kernel_trivial
#print axioms StructureCompetition.IsolatedGaps.derivative_injective
#print axioms StructureCompetition.IsolatedGaps.space_size
#print axioms StructureCompetition.IsolatedGaps.size_agreement
#print axioms StructureCompetition.IsolatedGaps.derivative_onto
#print axioms StructureCompetition.IsolatedGaps.open_promotion_map

-- Detection.lean
#print axioms StructureCompetition.IsolatedGaps.RowProof.detect
#print axioms StructureCompetition.IsolatedGaps.Certified.independent
#print axioms StructureCompetition.IsolatedGaps.cast_a
#print axioms StructureCompetition.IsolatedGaps.witness_u
#print axioms StructureCompetition.IsolatedGaps.witness_d
#print axioms StructureCompetition.IsolatedGaps.witness_w

-- Dilation.lean
#print axioms StructureCompetition.IsolatedGaps.cube_surjective
#print axioms StructureCompetition.IsolatedGaps.root3_continuous
#print axioms StructureCompetition.IsolatedGaps.root3_cube
#print axioms StructureCompetition.IsolatedGaps.cube_root3
#print axioms StructureCompetition.IsolatedGaps.root3_ne
#print axioms StructureCompetition.IsolatedGaps.dilate_row
#print axioms StructureCompetition.IsolatedGaps.dilate_degree
#print axioms StructureCompetition.IsolatedGaps.dilate_one
#print axioms StructureCompetition.IsolatedGaps.block_of_rows
#print axioms StructureCompetition.IsolatedGaps.dilate_block

-- Distant.lean
#print axioms StructureCompetition.IsolatedGaps.distant_two
#print axioms StructureCompetition.IsolatedGaps.RegularHit.fixed
#print axioms StructureCompetition.IsolatedGaps.slope_miss_bound
#print axioms StructureCompetition.IsolatedGaps.no_fixed_center

-- DropTwentyFour.lean
#print axioms StructureCompetition.IsolatedGaps.mem_first_rows
#print axioms StructureCompetition.IsolatedGaps.low_in_six
#print axioms StructureCompetition.IsolatedGaps.row28
#print axioms StructureCompetition.IsolatedGaps.known_partial
#print axioms StructureCompetition.IsolatedGaps.saved_eighth

-- DualSevenMinus.lean
#print axioms StructureCompetition.IsolatedGaps.dual_seven_minus_0
#print axioms StructureCompetition.IsolatedGaps.dual_seven_minus_1
#print axioms StructureCompetition.IsolatedGaps.dual_seven_minus_2
#print axioms StructureCompetition.IsolatedGaps.dual_seven_minus_3
#print axioms StructureCompetition.IsolatedGaps.dual_seven_minus_4
#print axioms StructureCompetition.IsolatedGaps.dual_seven_minus_5
#print axioms StructureCompetition.IsolatedGaps.dual_seven_minus_6
#print axioms StructureCompetition.IsolatedGaps.dual_seven_minus_7
#print axioms StructureCompetition.IsolatedGaps.dual_seven_minus_8
#print axioms StructureCompetition.IsolatedGaps.dual_seven_minus_9
#print axioms StructureCompetition.IsolatedGaps.dual_seven_minus_10
#print axioms StructureCompetition.IsolatedGaps.dual_seven_minus_11
#print axioms StructureCompetition.IsolatedGaps.certificate_seven_minus

-- DualSevenPlus.lean
#print axioms StructureCompetition.IsolatedGaps.dual_seven_plus_0
#print axioms StructureCompetition.IsolatedGaps.dual_seven_plus_1
#print axioms StructureCompetition.IsolatedGaps.dual_seven_plus_2
#print axioms StructureCompetition.IsolatedGaps.dual_seven_plus_3
#print axioms StructureCompetition.IsolatedGaps.dual_seven_plus_4
#print axioms StructureCompetition.IsolatedGaps.dual_seven_plus_5
#print axioms StructureCompetition.IsolatedGaps.dual_seven_plus_6
#print axioms StructureCompetition.IsolatedGaps.dual_seven_plus_7
#print axioms StructureCompetition.IsolatedGaps.dual_seven_plus_8
#print axioms StructureCompetition.IsolatedGaps.dual_seven_plus_9
#print axioms StructureCompetition.IsolatedGaps.dual_seven_plus_10
#print axioms StructureCompetition.IsolatedGaps.dual_seven_plus_11
#print axioms StructureCompetition.IsolatedGaps.certificate_seven_plus

-- DualSixMinus.lean
#print axioms StructureCompetition.IsolatedGaps.dual_six_minus_0
#print axioms StructureCompetition.IsolatedGaps.dual_six_minus_1
#print axioms StructureCompetition.IsolatedGaps.dual_six_minus_2
#print axioms StructureCompetition.IsolatedGaps.dual_six_minus_3
#print axioms StructureCompetition.IsolatedGaps.dual_six_minus_4
#print axioms StructureCompetition.IsolatedGaps.dual_six_minus_5
#print axioms StructureCompetition.IsolatedGaps.dual_six_minus_6
#print axioms StructureCompetition.IsolatedGaps.dual_six_minus_7
#print axioms StructureCompetition.IsolatedGaps.dual_six_minus_8
#print axioms StructureCompetition.IsolatedGaps.dual_six_minus_9
#print axioms StructureCompetition.IsolatedGaps.dual_six_minus_10
#print axioms StructureCompetition.IsolatedGaps.dual_six_minus_11
#print axioms StructureCompetition.IsolatedGaps.certificate_six_minus

-- DualSixPlus.lean
#print axioms StructureCompetition.IsolatedGaps.dual_six_plus_0
#print axioms StructureCompetition.IsolatedGaps.dual_six_plus_1
#print axioms StructureCompetition.IsolatedGaps.dual_six_plus_2
#print axioms StructureCompetition.IsolatedGaps.dual_six_plus_3
#print axioms StructureCompetition.IsolatedGaps.dual_six_plus_4
#print axioms StructureCompetition.IsolatedGaps.dual_six_plus_5
#print axioms StructureCompetition.IsolatedGaps.dual_six_plus_6
#print axioms StructureCompetition.IsolatedGaps.dual_six_plus_7
#print axioms StructureCompetition.IsolatedGaps.dual_six_plus_8
#print axioms StructureCompetition.IsolatedGaps.dual_six_plus_9
#print axioms StructureCompetition.IsolatedGaps.dual_six_plus_10
#print axioms StructureCompetition.IsolatedGaps.dual_six_plus_11
#print axioms StructureCompetition.IsolatedGaps.certificate_six_plus

-- Exception.lean
#print axioms StructureCompetition.IsolatedGaps.relations_countable
#print axioms StructureCompetition.IsolatedGaps.relation_rows
#print axioms StructureCompetition.IsolatedGaps.relation_witness
#print axioms StructureCompetition.IsolatedGaps.independent_vectors
#print axioms StructureCompetition.IsolatedGaps.thin_of_dependent
#print axioms StructureCompetition.IsolatedGaps.Thin.null
#print axioms StructureCompetition.IsolatedGaps.Thin.empty
#print axioms StructureCompetition.IsolatedGaps.unrestricted_thin

-- Families.lean
#print axioms StructureCompetition.IsolatedGaps.family_rank
#print axioms StructureCompetition.IsolatedGaps.family_iff
#print axioms StructureCompetition.IsolatedGaps.unique_choices
#print axioms StructureCompetition.IsolatedGaps.hit_iff
#print axioms StructureCompetition.IsolatedGaps.boundary_readout
#print axioms StructureCompetition.IsolatedGaps.miss_iff

-- FinalCharge.lean
#print axioms StructureCompetition.IsolatedGaps.final_readout
#print axioms StructureCompetition.IsolatedGaps.last_cost
#print axioms StructureCompetition.IsolatedGaps.exit_at

-- Fixed.lean
#print axioms StructureCompetition.IsolatedGaps.clean_low_rows
#print axioms StructureCompetition.IsolatedGaps.residue_low
#print axioms StructureCompetition.IsolatedGaps.residue_bare
#print axioms StructureCompetition.IsolatedGaps.fixed_test
#print axioms StructureCompetition.IsolatedGaps.fixed_iff

-- Fold.lean
#print axioms StructureCompetition.IsolatedGaps.unitRow_coeff
#print axioms StructureCompetition.IsolatedGaps.unitRow_bare
#print axioms StructureCompetition.IsolatedGaps.normSq_zero
#print axioms StructureCompetition.IsolatedGaps.normSq_unit
#print axioms StructureCompetition.IsolatedGaps.normSq_nonneg
#print axioms StructureCompetition.IsolatedGaps.fifth_le
#print axioms StructureCompetition.IsolatedGaps.radius_nonneg
#print axioms StructureCompetition.IsolatedGaps.radius_ge
#print axioms StructureCompetition.IsolatedGaps.radius_zero
#print axioms StructureCompetition.IsolatedGaps.fold_iff
#print axioms StructureCompetition.IsolatedGaps.fold_exists
#print axioms StructureCompetition.IsolatedGaps.fold_choices

-- Forward.lean
#print axioms StructureCompetition.IsolatedGaps.Next.covered
#print axioms StructureCompetition.IsolatedGaps.Covered.space
#print axioms StructureCompetition.IsolatedGaps.Basic.cases_head
#print axioms StructureCompetition.IsolatedGaps.normal_shift
#print axioms StructureCompetition.IsolatedGaps.one_base
#print axioms StructureCompetition.IsolatedGaps.one_gate
#print axioms StructureCompetition.IsolatedGaps.one_gate_covered

-- FreeHeads.lean
#print axioms StructureCompetition.IsolatedGaps.arbitrary_prefix
#print axioms StructureCompetition.IsolatedGaps.prefix_size
#print axioms StructureCompetition.IsolatedGaps.prefix_known
#print axioms StructureCompetition.IsolatedGaps.actual_funded
#print axioms StructureCompetition.IsolatedGaps.actual_bound
#print axioms StructureCompetition.IsolatedGaps.free_cost
#print axioms StructureCompetition.IsolatedGaps.free_dependence

-- Full.lean
#print axioms StructureCompetition.IsolatedGaps.InImage.scale
#print axioms StructureCompetition.IsolatedGaps.InImage.full
#print axioms StructureCompetition.IsolatedGaps.Covered.exact
#print axioms StructureCompetition.IsolatedGaps.Full.change
#print axioms StructureCompetition.IsolatedGaps.Full.normal
#print axioms StructureCompetition.IsolatedGaps.zero_full
#print axioms StructureCompetition.IsolatedGaps.full_iff
#print axioms StructureCompetition.IsolatedGaps.every_exact

-- FullPromotion.lean
#print axioms StructureCompetition.IsolatedGaps.normalized_saturate
#print axioms StructureCompetition.IsolatedGaps.lift_interior
#print axioms StructureCompetition.IsolatedGaps.full_promotion

-- Genuine.lean
#print axioms StructureCompetition.IsolatedGaps.param_H
#print axioms StructureCompetition.IsolatedGaps.param_L
#print axioms StructureCompetition.IsolatedGaps.param_real
#print axioms StructureCompetition.IsolatedGaps.var_actual
#print axioms StructureCompetition.IsolatedGaps.semi_free
#print axioms StructureCompetition.IsolatedGaps.semi_genuine
#print axioms StructureCompetition.IsolatedGaps.genuine_thin
#print axioms StructureCompetition.IsolatedGaps.genuine_scale

-- Head.lean
#print axioms StructureCompetition.IsolatedGaps.top_log
#print axioms StructureCompetition.IsolatedGaps.twenty_log
#print axioms StructureCompetition.IsolatedGaps.square_log
#print axioms StructureCompetition.IsolatedGaps.fortyFour_log
#print axioms StructureCompetition.IsolatedGaps.actual_log
#print axioms StructureCompetition.IsolatedGaps.log_formula
#print axioms StructureCompetition.IsolatedGaps.read_log

-- HeadDerivative.lean
#print axioms StructureCompetition.IsolatedGaps.make_line
#print axioms StructureCompetition.IsolatedGaps.fifth_line
#print axioms StructureCompetition.IsolatedGaps.high_deriv
#print axioms StructureCompetition.IsolatedGaps.high_vanishes
#print axioms StructureCompetition.IsolatedGaps.fifth_vanishes

-- Header.lean
#print axioms StructureCompetition.IsolatedGaps.header_rows
#print axioms StructureCompetition.IsolatedGaps.Head.degree
#print axioms StructureCompetition.IsolatedGaps.Head.top
#print axioms StructureCompetition.IsolatedGaps.Head.center
#print axioms StructureCompetition.IsolatedGaps.Head.tail_degree
#print axioms StructureCompetition.IsolatedGaps.Head.tail_fifth
#print axioms StructureCompetition.IsolatedGaps.head_add

-- HighBlocks.lean
#print axioms StructureCompetition.IsolatedGaps.extra_mem
#print axioms StructureCompetition.IsolatedGaps.moving_mem
#print axioms StructureCompetition.IsolatedGaps.large_block
#print axioms StructureCompetition.IsolatedGaps.genuine_mem

-- Hyperplane.lean
#print axioms StructureCompetition.IsolatedGaps.negative_open
#print axioms StructureCompetition.IsolatedGaps.sign_at_drop
#print axioms StructureCompetition.IsolatedGaps.region_exact
#print axioms StructureCompetition.IsolatedGaps.region_closure
#print axioms StructureCompetition.IsolatedGaps.drop_neighborhood
#print axioms StructureCompetition.IsolatedGaps.region_nonempty
#print axioms StructureCompetition.IsolatedGaps.drop_closure

-- Incidence.lean
#print axioms StructureCompetition.IsolatedGaps.perturb_cont
#print axioms StructureCompetition.IsolatedGaps.perturb_add
#print axioms StructureCompetition.IsolatedGaps.perturb_coeff
#print axioms StructureCompetition.IsolatedGaps.incidence_closed
#print axioms StructureCompetition.IsolatedGaps.HasLine.normalized
#print axioms StructureCompetition.IsolatedGaps.closed_lines
#print axioms StructureCompetition.IsolatedGaps.plane_ruled

-- Input.lean
#print axioms StructureCompetition.IsolatedGaps.input_cont
#print axioms StructureCompetition.IsolatedGaps.input_eval
#print axioms StructureCompetition.IsolatedGaps.input_inverse
#print axioms StructureCompetition.IsolatedGaps.saturate_input
#print axioms StructureCompetition.IsolatedGaps.thick_input
#print axioms StructureCompetition.IsolatedGaps.added_input
#print axioms StructureCompetition.IsolatedGaps.augmented_input
#print axioms StructureCompetition.IsolatedGaps.affine_closed

-- IntegerRows.lean
#print axioms StructureCompetition.IsolatedGaps.terms_append
#print axioms StructureCompetition.IsolatedGaps.shift_real
#print axioms StructureCompetition.IsolatedGaps.product_real
#print axioms StructureCompetition.IsolatedGaps.lookup_single
#print axioms StructureCompetition.IsolatedGaps.lookup_real
#print axioms StructureCompetition.IsolatedGaps.lookup_multiple

-- Interior.lean
#print axioms StructureCompetition.IsolatedGaps.step_gate
#print axioms StructureCompetition.IsolatedGaps.step_closed_scale
#print axioms StructureCompetition.IsolatedGaps.source_open
#print axioms StructureCompetition.IsolatedGaps.open_normal_promotion
#print axioms StructureCompetition.IsolatedGaps.image_interior

-- JointImage.lean
#print axioms StructureCompetition.IsolatedGaps.Basic.readout
#print axioms StructureCompetition.IsolatedGaps.extended_iff
#print axioms StructureCompetition.IsolatedGaps.image_test
#print axioms StructureCompetition.IsolatedGaps.prescribed_gap

-- Levels.lean
#print axioms StructureCompetition.IsolatedGaps.Level.degree_formula
#print axioms StructureCompetition.IsolatedGaps.Level.k_pos
#print axioms StructureCompetition.IsolatedGaps.Level.height_pos
#print axioms StructureCompetition.IsolatedGaps.Level.degree_pos
#print axioms StructureCompetition.IsolatedGaps.product_eq
#print axioms StructureCompetition.IsolatedGaps.old_program
#print axioms StructureCompetition.IsolatedGaps.old_V
#print axioms StructureCompetition.IsolatedGaps.unrestricted_program
#print axioms StructureCompetition.IsolatedGaps.parallel_program

-- Lines.lean
#print axioms StructureCompetition.IsolatedGaps.HasLine.mono
#print axioms StructureCompetition.IsolatedGaps.saturated_line
#print axioms StructureCompetition.IsolatedGaps.Basic.early
#print axioms StructureCompetition.IsolatedGaps.Reach.early
#print axioms StructureCompetition.IsolatedGaps.Prepared.early
#print axioms StructureCompetition.IsolatedGaps.total_line
#print axioms StructureCompetition.IsolatedGaps.genuine_line

-- Literal.lean
#print axioms StructureCompetition.IsolatedGaps.compare
#print axioms StructureCompetition.IsolatedGaps.dense_rule
#print axioms StructureCompetition.IsolatedGaps.actual_gap
#print axioms StructureCompetition.IsolatedGaps.open_off_closure
#print axioms StructureCompetition.IsolatedGaps.off_exact
#print axioms StructureCompetition.IsolatedGaps.literal_scale
#print axioms StructureCompetition.IsolatedGaps.zero_literal
#print axioms StructureCompetition.IsolatedGaps.literal_zero
#print axioms StructureCompetition.IsolatedGaps.literal_positive

-- LiteralProperties.lean
#print axioms StructureCompetition.IsolatedGaps.fromBasic_iff
#print axioms StructureCompetition.IsolatedGaps.semi_fromBasic
#print axioms StructureCompetition.IsolatedGaps.literal_semi
#print axioms StructureCompetition.IsolatedGaps.literal_input
#print axioms StructureCompetition.IsolatedGaps.literal_line
#print axioms StructureCompetition.IsolatedGaps.literal_closed_semi

-- LocalChart.lean
#print axioms StructureCompetition.IsolatedGaps.coefficient_cont
#print axioms StructureCompetition.IsolatedGaps.translates_poly
#print axioms StructureCompetition.IsolatedGaps.offset_cont
#print axioms StructureCompetition.IsolatedGaps.centered_cont
#print axioms StructureCompetition.IsolatedGaps.beta_cont
#print axioms StructureCompetition.IsolatedGaps.canonical_cont
#print axioms StructureCompetition.IsolatedGaps.decode_cont
#print axioms StructureCompetition.IsolatedGaps.localData_cont

-- Loose.lean
#print axioms StructureCompetition.IsolatedGaps.fees_mono
#print axioms StructureCompetition.IsolatedGaps.record_element
#print axioms StructureCompetition.IsolatedGaps.loose_gate
#print axioms StructureCompetition.IsolatedGaps.loose_extension

-- Margins.lean
#print axioms StructureCompetition.IsolatedGaps.rows_strip
#print axioms StructureCompetition.IsolatedGaps.prefix_rows
#print axioms StructureCompetition.IsolatedGaps.residual_rows
#print axioms StructureCompetition.IsolatedGaps.margin_poly
#print axioms StructureCompetition.IsolatedGaps.semi_miss

-- Meet.lean
#print axioms StructureCompetition.IsolatedGaps.k_ge_three
#print axioms StructureCompetition.IsolatedGaps.old_intersection
#print axioms StructureCompetition.IsolatedGaps.pair_injective

-- MoveTest.lean
#print axioms StructureCompetition.IsolatedGaps.nominal_bound
#print axioms StructureCompetition.IsolatedGaps.cost_of_move
#print axioms StructureCompetition.IsolatedGaps.signed_product
#print axioms StructureCompetition.IsolatedGaps.slope_quotient
#print axioms StructureCompetition.IsolatedGaps.power53_sign

-- Moving.lean
#print axioms StructureCompetition.IsolatedGaps.slope_inv
#print axioms StructureCompetition.IsolatedGaps.FamilyEquation.readout
#print axioms StructureCompetition.IsolatedGaps.Signed.abs
#print axioms StructureCompetition.IsolatedGaps.Signed.square
#print axioms StructureCompetition.IsolatedGaps.Signed.ne_zero
#print axioms StructureCompetition.IsolatedGaps.Magnitude.pos
#print axioms StructureCompetition.IsolatedGaps.Magnitude.lower
#print axioms StructureCompetition.IsolatedGaps.Magnitude.upper

-- Negative.lean
#print axioms StructureCompetition.IsolatedGaps.translate_second
#print axioms StructureCompetition.IsolatedGaps.center_sign
#print axioms StructureCompetition.IsolatedGaps.negative_center
#print axioms StructureCompetition.IsolatedGaps.negative_full

-- OldFamily.lean
#print axioms StructureCompetition.IsolatedGaps.var_early
#print axioms StructureCompetition.IsolatedGaps.var_old
#print axioms StructureCompetition.IsolatedGaps.chart_rows
#print axioms StructureCompetition.IsolatedGaps.candidate_bounded
#print axioms StructureCompetition.IsolatedGaps.var_candidate

-- OldSpaces.lean
#print axioms StructureCompetition.IsolatedGaps.multiply
#print axioms StructureCompetition.IsolatedGaps.twenty_block
#print axioms StructureCompetition.IsolatedGaps.square_block
#print axioms StructureCompetition.IsolatedGaps.fortyFour_block
#print axioms StructureCompetition.IsolatedGaps.product_block
#print axioms StructureCompetition.IsolatedGaps.old_bounded
#print axioms StructureCompetition.IsolatedGaps.old_rank
#print axioms StructureCompetition.IsolatedGaps.cap_gap
#print axioms StructureCompetition.IsolatedGaps.state_rank

-- OpenChart.lean
#print axioms StructureCompetition.IsolatedGaps.local_test
#print axioms StructureCompetition.IsolatedGaps.open_at_miss
#print axioms StructureCompetition.IsolatedGaps.miss_survives

-- OpenMiss.lean
#print axioms StructureCompetition.IsolatedGaps.test_polynomial
#print axioms StructureCompetition.IsolatedGaps.single_test
#print axioms StructureCompetition.IsolatedGaps.image_union
#print axioms StructureCompetition.IsolatedGaps.closed_single
#print axioms StructureCompetition.IsolatedGaps.closed_exact
#print axioms StructureCompetition.IsolatedGaps.single_semi
#print axioms StructureCompetition.IsolatedGaps.image_semi
#print axioms StructureCompetition.IsolatedGaps.single_not_dense
#print axioms StructureCompetition.IsolatedGaps.gap_iff
#print axioms StructureCompetition.IsolatedGaps.ball_gap
#print axioms StructureCompetition.IsolatedGaps.closed_coverage

-- Operands.lean
#print axioms StructureCompetition.IsolatedGaps.twelve_old
#print axioms StructureCompetition.IsolatedGaps.starting_base
#print axioms StructureCompetition.IsolatedGaps.continued_base
#print axioms StructureCompetition.IsolatedGaps.Base.space_bound
#print axioms StructureCompetition.IsolatedGaps.Base.space_dichotomy
#print axioms StructureCompetition.IsolatedGaps.Base.space_twelve
#print axioms StructureCompetition.IsolatedGaps.Base.pairs

-- Orbit.lean
#print axioms StructureCompetition.IsolatedGaps.Related.refl
#print axioms StructureCompetition.IsolatedGaps.Related.trans
#print axioms StructureCompetition.IsolatedGaps.Related.symm
#print axioms StructureCompetition.IsolatedGaps.Related.degree
#print axioms StructureCompetition.IsolatedGaps.related_center
#print axioms StructureCompetition.IsolatedGaps.related_dilate
#print axioms StructureCompetition.IsolatedGaps.related_canonical
#print axioms StructureCompetition.IsolatedGaps.related_scale

-- Original.lean
#print axioms StructureCompetition.IsolatedGaps.literal_subset
#print axioms StructureCompetition.IsolatedGaps.joint_upper
#print axioms StructureCompetition.IsolatedGaps.joint_semi
#print axioms StructureCompetition.IsolatedGaps.joint_scale
#print axioms StructureCompetition.IsolatedGaps.joint_line
#print axioms StructureCompetition.IsolatedGaps.joint_convex
#print axioms StructureCompetition.IsolatedGaps.original_dense
#print axioms StructureCompetition.IsolatedGaps.jointCone_zero
#print axioms StructureCompetition.IsolatedGaps.original_no_transfer

-- Output.lean
#print axioms StructureCompetition.IsolatedGaps.program_first_gate
#print axioms StructureCompetition.IsolatedGaps.output_succ
#print axioms StructureCompetition.IsolatedGaps.make_short
#print axioms StructureCompetition.IsolatedGaps.semi_output

-- Overshoot.lean
#print axioms StructureCompetition.IsolatedGaps.Prepared.strip
#print axioms StructureCompetition.IsolatedGaps.strip_avoid
#print axioms StructureCompetition.IsolatedGaps.no_first
#print axioms StructureCompetition.IsolatedGaps.no_overshoot

-- Payments.lean
#print axioms StructureCompetition.IsolatedGaps.drop_payment
#print axioms StructureCompetition.IsolatedGaps.first_payment
#print axioms StructureCompetition.IsolatedGaps.record_new
#print axioms StructureCompetition.IsolatedGaps.enter_first

-- Persistence.lean
#print axioms StructureCompetition.IsolatedGaps.sample_make
#print axioms StructureCompetition.IsolatedGaps.sample_missed
#print axioms StructureCompetition.IsolatedGaps.dense_union
#print axioms StructureCompetition.IsolatedGaps.enhanced_dense
#print axioms StructureCompetition.IsolatedGaps.genuine_dense

-- PhysicalColumns.lean
#print axioms StructureCompetition.IsolatedGaps.basisU_mem
#print axioms StructureCompetition.IsolatedGaps.column_d_mem
#print axioms StructureCompetition.IsolatedGaps.w_basis
#print axioms StructureCompetition.IsolatedGaps.w_twenty
#print axioms StructureCompetition.IsolatedGaps.column_w_mem
#print axioms StructureCompetition.IsolatedGaps.real_U
#print axioms StructureCompetition.IsolatedGaps.real_column

-- Pivots.lean
#print axioms StructureCompetition.IsolatedGaps.clearV_rule
#print axioms StructureCompetition.IsolatedGaps.strip_rule
#print axioms StructureCompetition.IsolatedGaps.rows_size
#print axioms StructureCompetition.IsolatedGaps.rows_bounded
#print axioms StructureCompetition.IsolatedGaps.off_high
#print axioms StructureCompetition.IsolatedGaps.strip_bare
#print axioms StructureCompetition.IsolatedGaps.strip_high
#print axioms StructureCompetition.IsolatedGaps.strip_fifth

-- PlaneSigns.lean
#print axioms StructureCompetition.IsolatedGaps.side_zero
#print axioms StructureCompetition.IsolatedGaps.side_mix
#print axioms StructureCompetition.IsolatedGaps.opposite_sides

-- PolynomialRows.lean
#print axioms StructureCompetition.IsolatedGaps.basis_rows
#print axioms StructureCompetition.IsolatedGaps.d_rows
#print axioms StructureCompetition.IsolatedGaps.w_rows
#print axioms StructureCompetition.IsolatedGaps.combined_rows
#print axioms StructureCompetition.IsolatedGaps.promoted_rows
#print axioms StructureCompetition.IsolatedGaps.decoded_tail_rows

-- Prefixes.lean
#print axioms StructureCompetition.IsolatedGaps.k_nonzero
#print axioms StructureCompetition.IsolatedGaps.k_sub_one_ne
#print axioms StructureCompetition.IsolatedGaps.head_rule
#print axioms StructureCompetition.IsolatedGaps.wide_head
#print axioms StructureCompetition.IsolatedGaps.normal_head
#print axioms StructureCompetition.IsolatedGaps.zero_head
#print axioms StructureCompetition.IsolatedGaps.arbitrary_drops

-- Prepared.lean
#print axioms StructureCompetition.IsolatedGaps.freeRows_size
#print axioms StructureCompetition.IsolatedGaps.pivots_card
#print axioms StructureCompetition.IsolatedGaps.Basic.prepared
#print axioms StructureCompetition.IsolatedGaps.Prepared.one
#print axioms StructureCompetition.IsolatedGaps.Prepared.dichotomy
#print axioms StructureCompetition.IsolatedGaps.Prepared.bound
#print axioms StructureCompetition.IsolatedGaps.Prepared.rank

-- PromotedState.lean
#print axioms StructureCompetition.IsolatedGaps.extraRead_degree
#print axioms StructureCompetition.IsolatedGaps.extraRead_mem
#print axioms StructureCompetition.IsolatedGaps.source_state
#print axioms StructureCompetition.IsolatedGaps.promoted_state
#print axioms StructureCompetition.IsolatedGaps.exact_promotion

-- Promotion.lean
#print axioms StructureCompetition.IsolatedGaps.log_short
#print axioms StructureCompetition.IsolatedGaps.log_twelve
#print axioms StructureCompetition.IsolatedGaps.Form.drops
#print axioms StructureCompetition.IsolatedGaps.gate_drops
#print axioms StructureCompetition.IsolatedGaps.Head.log
#print axioms StructureCompetition.IsolatedGaps.from_log
#print axioms StructureCompetition.IsolatedGaps.promote

-- PromotionMap.lean
#print axioms StructureCompetition.IsolatedGaps.seed_decode
#print axioms StructureCompetition.IsolatedGaps.seed_prefix
#print axioms StructureCompetition.IsolatedGaps.base_value
#print axioms StructureCompetition.IsolatedGaps.factor_mem
#print axioms StructureCompetition.IsolatedGaps.factor_block
#print axioms StructureCompetition.IsolatedGaps.factor_log

-- Pullback.lean
#print axioms StructureCompetition.IsolatedGaps.affine_degree
#print axioms StructureCompetition.IsolatedGaps.comp_degree
#print axioms StructureCompetition.IsolatedGaps.compose_affine
#print axioms StructureCompetition.IsolatedGaps.affine_id
#print axioms StructureCompetition.IsolatedGaps.scale_coeff
#print axioms StructureCompetition.IsolatedGaps.affine_coeff
#print axioms StructureCompetition.IsolatedGaps.translate_top
#print axioms StructureCompetition.IsolatedGaps.translate_next
#print axioms StructureCompetition.IsolatedGaps.top_affine
#print axioms StructureCompetition.IsolatedGaps.next_affine

-- Quantify.lean
#print axioms StructureCompetition.IsolatedGaps.after_iff
#print axioms StructureCompetition.IsolatedGaps.off_rows
#print axioms StructureCompetition.IsolatedGaps.after_semi
#print axioms StructureCompetition.IsolatedGaps.comp_rows

-- QuarticPlane.lean
#print axioms StructureCompetition.IsolatedGaps.slope_small
#print axioms StructureCompetition.IsolatedGaps.quartic_coeff
#print axioms StructureCompetition.IsolatedGaps.slope_iff
#print axioms StructureCompetition.IsolatedGaps.lift_low
#print axioms StructureCompetition.IsolatedGaps.coordinate_add
#print axioms StructureCompetition.IsolatedGaps.degree_add_small

-- Readouts.lean
#print axioms StructureCompetition.IsolatedGaps.monic_member
#print axioms StructureCompetition.IsolatedGaps.above_eq
#print axioms StructureCompetition.IsolatedGaps.Head.read
#print axioms StructureCompetition.IsolatedGaps.Head.bare
#print axioms StructureCompetition.IsolatedGaps.Head.reduced_fifth
#print axioms StructureCompetition.IsolatedGaps.readout_iff
#print axioms StructureCompetition.IsolatedGaps.reduced_readout
#print axioms StructureCompetition.IsolatedGaps.bare_reduced
#print axioms StructureCompetition.IsolatedGaps.zero_slice_readout

-- RecoverRows.lean
#print axioms StructureCompetition.IsolatedGaps.combination_linear
#print axioms StructureCompetition.IsolatedGaps.combination_zero
#print axioms StructureCompetition.IsolatedGaps.combination_mem
#print axioms StructureCompetition.IsolatedGaps.combined
#print axioms StructureCompetition.IsolatedGaps.modulo_independent
#print axioms StructureCompetition.IsolatedGaps.row_recovery

-- Reduction.lean
#print axioms StructureCompetition.IsolatedGaps.Off.sub
#print axioms StructureCompetition.IsolatedGaps.Rule.zero
#print axioms StructureCompetition.IsolatedGaps.Rule.eq_iff
#print axioms StructureCompetition.IsolatedGaps.Rule.fix
#print axioms StructureCompetition.IsolatedGaps.Rule.invariant
#print axioms StructureCompetition.IsolatedGaps.Rule.above
#print axioms StructureCompetition.IsolatedGaps.Rule.extend
#print axioms StructureCompetition.IsolatedGaps.base_rule

-- RegularSlopes.lean
#print axioms StructureCompetition.IsolatedGaps.slope_derivative
#print axioms StructureCompetition.IsolatedGaps.regular_iff
#print axioms StructureCompetition.IsolatedGaps.low_bound
#print axioms StructureCompetition.IsolatedGaps.two_failures

-- Repeated.lean
#print axioms StructureCompetition.IsolatedGaps.defect_derivative
#print axioms StructureCompetition.IsolatedGaps.repeated_test
#print axioms StructureCompetition.IsolatedGaps.quadratic_secant
#print axioms StructureCompetition.IsolatedGaps.quadratic_three
#print axioms StructureCompetition.IsolatedGaps.distinct_root

-- RootBound.lean
#print axioms StructureCompetition.IsolatedGaps.cubic_bound
#print axioms StructureCompetition.IsolatedGaps.line_root_bound
#print axioms StructureCompetition.IsolatedGaps.parameter_bound

-- Rows.lean
#print axioms StructureCompetition.IsolatedGaps.Rows.fixed
#print axioms StructureCompetition.IsolatedGaps.Rows.add
#print axioms StructureCompetition.IsolatedGaps.Rows.sub
#print axioms StructureCompetition.IsolatedGaps.Rows.mul
#print axioms StructureCompetition.IsolatedGaps.Rows.scale
#print axioms StructureCompetition.IsolatedGaps.Rows.pow
#print axioms StructureCompetition.IsolatedGaps.Rows.scalar
#print axioms StructureCompetition.IsolatedGaps.Rows.sum
#print axioms StructureCompetition.IsolatedGaps.Rows.trimmed
#print axioms StructureCompetition.IsolatedGaps.Rows.early
#print axioms StructureCompetition.IsolatedGaps.Rows.head
#print axioms StructureCompetition.IsolatedGaps.Rows.square_sum
#print axioms StructureCompetition.IsolatedGaps.Rows.radius_poly

-- Saturation.lean
#print axioms StructureCompetition.IsolatedGaps.transformed_rows
#print axioms StructureCompetition.IsolatedGaps.saturate_iff
#print axioms StructureCompetition.IsolatedGaps.semi_saturate
#print axioms StructureCompetition.IsolatedGaps.semi_after

-- ScalarRoot.lean
#print axioms StructureCompetition.IsolatedGaps.signed_value
#print axioms StructureCompetition.IsolatedGaps.choose_signs
#print axioms StructureCompetition.IsolatedGaps.large_sign
#print axioms StructureCompetition.IsolatedGaps.find_root

-- Scale.lean
#print axioms StructureCompetition.IsolatedGaps.high_output
#print axioms StructureCompetition.IsolatedGaps.rescale_top
#print axioms StructureCompetition.IsolatedGaps.add_block
#print axioms StructureCompetition.IsolatedGaps.add_short
#print axioms StructureCompetition.IsolatedGaps.high_span
#print axioms StructureCompetition.IsolatedGaps.Base.factor
#print axioms StructureCompetition.IsolatedGaps.top_difference
#print axioms StructureCompetition.IsolatedGaps.readout_state

-- ScaleChoice.lean
#print axioms StructureCompetition.IsolatedGaps.failed_scale
#print axioms StructureCompetition.IsolatedGaps.good_scale

-- SecondRows.lean
#print axioms StructureCompetition.IsolatedGaps.meet_step
#print axioms StructureCompetition.IsolatedGaps.second_log
#print axioms StructureCompetition.IsolatedGaps.second_H
#print axioms StructureCompetition.IsolatedGaps.second_T
#print axioms StructureCompetition.IsolatedGaps.second_twenty
#print axioms StructureCompetition.IsolatedGaps.second_square
#print axioms StructureCompetition.IsolatedGaps.second_fortyFour

-- SeedFold.lean
#print axioms StructureCompetition.IsolatedGaps.seedB_bound
#print axioms StructureCompetition.IsolatedGaps.seed_head
#print axioms StructureCompetition.IsolatedGaps.seed_reduced_off
#print axioms StructureCompetition.IsolatedGaps.seed_projection
#print axioms StructureCompetition.IsolatedGaps.seed_strict

-- Seeds.lean
#print axioms StructureCompetition.IsolatedGaps.all_certified
#print axioms StructureCompetition.IsolatedGaps.real_H
#print axioms StructureCompetition.IsolatedGaps.real_L
#print axioms StructureCompetition.IsolatedGaps.real_T
#print axioms StructureCompetition.IsolatedGaps.real_D
#print axioms StructureCompetition.IsolatedGaps.real_Q
#print axioms StructureCompetition.IsolatedGaps.seedD_mem
#print axioms StructureCompetition.IsolatedGaps.seedD_block

-- Separation.lean
#print axioms StructureCompetition.IsolatedGaps.positive_window
#print axioms StructureCompetition.IsolatedGaps.isolated_error
#print axioms StructureCompetition.IsolatedGaps.off_error
#print axioms StructureCompetition.IsolatedGaps.no_transfer
#print axioms StructureCompetition.IsolatedGaps.separate_errors
#print axioms StructureCompetition.IsolatedGaps.worst_attained
#print axioms StructureCompetition.IsolatedGaps.bounded_error

-- SignedScale.lean
#print axioms StructureCompetition.IsolatedGaps.scaled_terms
#print axioms StructureCompetition.IsolatedGaps.scaled_equation
#print axioms StructureCompetition.IsolatedGaps.Moves.dilate

-- Simple.lean
#print axioms StructureCompetition.IsolatedGaps.simple_root
#print axioms StructureCompetition.IsolatedGaps.far_moves
#print axioms StructureCompetition.IsolatedGaps.RegularMove.moves

-- Slices.lean
#print axioms StructureCompetition.IsolatedGaps.Short.substitute
#print axioms StructureCompetition.IsolatedGaps.short_affine
#print axioms StructureCompetition.IsolatedGaps.semi_related
#print axioms StructureCompetition.IsolatedGaps.full_slices

-- SlopeChart.lean
#print axioms StructureCompetition.IsolatedGaps.clean_rows
#print axioms StructureCompetition.IsolatedGaps.fixedCost_poly
#print axioms StructureCompetition.IsolatedGaps.fixedRegion_test
#print axioms StructureCompetition.IsolatedGaps.fixedRegion_closed
#print axioms StructureCompetition.IsolatedGaps.fixedRegion_semi
#print axioms StructureCompetition.IsolatedGaps.smallCost_continuous
#print axioms StructureCompetition.IsolatedGaps.safe_open
#print axioms StructureCompetition.IsolatedGaps.safe_excludes

-- SlopeNeighborhood.lean
#print axioms StructureCompetition.IsolatedGaps.sample_safe
#print axioms StructureCompetition.IsolatedGaps.recover_slope
#print axioms StructureCompetition.IsolatedGaps.slope_neighborhood
#print axioms StructureCompetition.IsolatedGaps.thick_misses
#print axioms StructureCompetition.IsolatedGaps.make_scale
#print axioms StructureCompetition.IsolatedGaps.thick_scale

-- SlopeSemi.lean
#print axioms StructureCompetition.IsolatedGaps.semi_signed
#print axioms StructureCompetition.IsolatedGaps.semi_magnitude
#print axioms StructureCompetition.IsolatedGaps.semi_moves
#print axioms StructureCompetition.IsolatedGaps.semi_extra
#print axioms StructureCompetition.IsolatedGaps.semi_slopes
#print axioms StructureCompetition.IsolatedGaps.semi_thick

-- Slopes.lean
#print axioms StructureCompetition.IsolatedGaps.first_power
#print axioms StructureCompetition.IsolatedGaps.slope_low_program
#print axioms StructureCompetition.IsolatedGaps.sixth_identity
#print axioms StructureCompetition.IsolatedGaps.slope_six_program
#print axioms StructureCompetition.IsolatedGaps.slope_program

-- Smooth.lean
#print axioms StructureCompetition.IsolatedGaps.poly_smooth
#print axioms StructureCompetition.IsolatedGaps.decode_smooth
#print axioms StructureCompetition.IsolatedGaps.target_smooth
#print axioms StructureCompetition.IsolatedGaps.along_derivative
#print axioms StructureCompetition.IsolatedGaps.null_on_line
#print axioms StructureCompetition.IsolatedGaps.null_coefficient

-- Strong.lean
#print axioms StructureCompetition.IsolatedGaps.augmented_semi
#print axioms StructureCompetition.IsolatedGaps.total_subset
#print axioms StructureCompetition.IsolatedGaps.augmented_scale
#print axioms StructureCompetition.IsolatedGaps.augmented_dense
#print axioms StructureCompetition.IsolatedGaps.augmented_closed_semi
#print axioms StructureCompetition.IsolatedGaps.strong_zero
#print axioms StructureCompetition.IsolatedGaps.strong_isolated
#print axioms StructureCompetition.IsolatedGaps.strong_no_transfer

-- Table.lean
#print axioms StructureCompetition.IsolatedGaps.entrance_bound
#print axioms StructureCompetition.IsolatedGaps.exits
#print axioms StructureCompetition.IsolatedGaps.history
#print axioms StructureCompetition.IsolatedGaps.payment_bound

-- Tails.lean
#print axioms StructureCompetition.IsolatedGaps.line_coeff
#print axioms StructureCompetition.IsolatedGaps.line_ends
#print axioms StructureCompetition.IsolatedGaps.axis_covered
#print axioms StructureCompetition.IsolatedGaps.line_covered

-- TargetDrops.lean
#print axioms StructureCompetition.IsolatedGaps.newG_slope
#print axioms StructureCompetition.IsolatedGaps.newG_nonzero
#print axioms StructureCompetition.IsolatedGaps.promoted_log
#print axioms StructureCompetition.IsolatedGaps.promoted_head
#print axioms StructureCompetition.IsolatedGaps.target_encode

-- TestRows.lean
#print axioms StructureCompetition.IsolatedGaps.checkAll_ok
#print axioms StructureCompetition.IsolatedGaps.weight_valid

-- Twice.lean
#print axioms StructureCompetition.IsolatedGaps.twice
#print axioms StructureCompetition.IsolatedGaps.two_gates
#print axioms StructureCompetition.IsolatedGaps.normalize_member
#print axioms StructureCompetition.IsolatedGaps.two_gates_covered

-- Unique.lean
#print axioms StructureCompetition.IsolatedGaps.centered_related
#print axioms StructureCompetition.IsolatedGaps.canonical_unique
#print axioms StructureCompetition.IsolatedGaps.zero_invariant

-- UnitBox.lean
#print axioms StructureCompetition.IsolatedGaps.box_rows
#print axioms StructureCompetition.IsolatedGaps.compact_box
#print axioms StructureCompetition.IsolatedGaps.score_continuous
#print axioms StructureCompetition.IsolatedGaps.unit_bound

-- Variable.lean
#print axioms StructureCompetition.IsolatedGaps.Rows.pull
#print axioms StructureCompetition.IsolatedGaps.Short.pull
#print axioms StructureCompetition.IsolatedGaps.Short.fixed
#print axioms StructureCompetition.IsolatedGaps.Short.sub
#print axioms StructureCompetition.IsolatedGaps.Short.mul
#print axioms StructureCompetition.IsolatedGaps.Short.scale
#print axioms StructureCompetition.IsolatedGaps.Rows.zero_test
#print axioms StructureCompetition.IsolatedGaps.variable_zero
#print axioms StructureCompetition.IsolatedGaps.VariableReg.pull
#print axioms StructureCompetition.IsolatedGaps.augmented_iff
#print axioms StructureCompetition.IsolatedGaps.VariableReg.extend

-- Window.lean
#print axioms StructureCompetition.IsolatedGaps.miss_bounds
#print axioms StructureCompetition.IsolatedGaps.window
#print axioms StructureCompetition.IsolatedGaps.Miss.window_lt
#print axioms StructureCompetition.IsolatedGaps.residual_header
#print axioms StructureCompetition.IsolatedGaps.center_miss
#print axioms StructureCompetition.IsolatedGaps.joint_gap
#print axioms StructureCompetition.IsolatedGaps.full_coverage
#print axioms StructureCompetition.IsolatedGaps.single_miss
#print axioms StructureCompetition.IsolatedGaps.isolate

-- Worst.lean
#print axioms StructureCompetition.IsolatedGaps.cone_zero_iff
#print axioms StructureCompetition.IsolatedGaps.joint_zero
