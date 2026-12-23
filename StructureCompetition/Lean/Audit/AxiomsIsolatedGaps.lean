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

-- Charge.lean
#print axioms StructureCompetition.IsolatedGaps.counted
#print axioms StructureCompetition.IsolatedGaps.first_normal
#print axioms StructureCompetition.IsolatedGaps.two_product_bound
#print axioms StructureCompetition.IsolatedGaps.unrestricted_two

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

-- DropTwentyFour.lean
#print axioms StructureCompetition.IsolatedGaps.mem_first_rows
#print axioms StructureCompetition.IsolatedGaps.low_in_six
#print axioms StructureCompetition.IsolatedGaps.row28
#print axioms StructureCompetition.IsolatedGaps.known_partial
#print axioms StructureCompetition.IsolatedGaps.saved_eighth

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

-- Head.lean
#print axioms StructureCompetition.IsolatedGaps.top_log
#print axioms StructureCompetition.IsolatedGaps.twenty_log
#print axioms StructureCompetition.IsolatedGaps.square_log
#print axioms StructureCompetition.IsolatedGaps.fortyFour_log
#print axioms StructureCompetition.IsolatedGaps.actual_log
#print axioms StructureCompetition.IsolatedGaps.log_formula
#print axioms StructureCompetition.IsolatedGaps.read_log

-- Header.lean
#print axioms StructureCompetition.IsolatedGaps.header_rows
#print axioms StructureCompetition.IsolatedGaps.Head.degree
#print axioms StructureCompetition.IsolatedGaps.Head.top
#print axioms StructureCompetition.IsolatedGaps.Head.center
#print axioms StructureCompetition.IsolatedGaps.Head.tail_degree
#print axioms StructureCompetition.IsolatedGaps.Head.tail_fifth
#print axioms StructureCompetition.IsolatedGaps.head_add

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

-- Pivots.lean
#print axioms StructureCompetition.IsolatedGaps.clearV_rule
#print axioms StructureCompetition.IsolatedGaps.strip_rule
#print axioms StructureCompetition.IsolatedGaps.rows_size
#print axioms StructureCompetition.IsolatedGaps.rows_bounded
#print axioms StructureCompetition.IsolatedGaps.off_high
#print axioms StructureCompetition.IsolatedGaps.strip_bare
#print axioms StructureCompetition.IsolatedGaps.strip_high
#print axioms StructureCompetition.IsolatedGaps.strip_fifth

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

-- Promotion.lean
#print axioms StructureCompetition.IsolatedGaps.log_short
#print axioms StructureCompetition.IsolatedGaps.log_twelve
#print axioms StructureCompetition.IsolatedGaps.Form.drops
#print axioms StructureCompetition.IsolatedGaps.gate_drops
#print axioms StructureCompetition.IsolatedGaps.Head.log
#print axioms StructureCompetition.IsolatedGaps.from_log
#print axioms StructureCompetition.IsolatedGaps.promote

-- Quantify.lean
#print axioms StructureCompetition.IsolatedGaps.after_iff
#print axioms StructureCompetition.IsolatedGaps.off_rows
#print axioms StructureCompetition.IsolatedGaps.after_semi
#print axioms StructureCompetition.IsolatedGaps.comp_rows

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

-- Reduction.lean
#print axioms StructureCompetition.IsolatedGaps.Off.sub
#print axioms StructureCompetition.IsolatedGaps.Rule.zero
#print axioms StructureCompetition.IsolatedGaps.Rule.eq_iff
#print axioms StructureCompetition.IsolatedGaps.Rule.fix
#print axioms StructureCompetition.IsolatedGaps.Rule.invariant
#print axioms StructureCompetition.IsolatedGaps.Rule.above
#print axioms StructureCompetition.IsolatedGaps.Rule.extend
#print axioms StructureCompetition.IsolatedGaps.base_rule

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

-- Scale.lean
#print axioms StructureCompetition.IsolatedGaps.high_output
#print axioms StructureCompetition.IsolatedGaps.rescale_top
#print axioms StructureCompetition.IsolatedGaps.add_block
#print axioms StructureCompetition.IsolatedGaps.add_short
#print axioms StructureCompetition.IsolatedGaps.high_span
#print axioms StructureCompetition.IsolatedGaps.Base.factor
#print axioms StructureCompetition.IsolatedGaps.top_difference
#print axioms StructureCompetition.IsolatedGaps.readout_state

-- SecondRows.lean
#print axioms StructureCompetition.IsolatedGaps.meet_step
#print axioms StructureCompetition.IsolatedGaps.second_log
#print axioms StructureCompetition.IsolatedGaps.second_H
#print axioms StructureCompetition.IsolatedGaps.second_T
#print axioms StructureCompetition.IsolatedGaps.second_twenty
#print axioms StructureCompetition.IsolatedGaps.second_square
#print axioms StructureCompetition.IsolatedGaps.second_fortyFour

-- Table.lean
#print axioms StructureCompetition.IsolatedGaps.entrance_bound
#print axioms StructureCompetition.IsolatedGaps.exits
#print axioms StructureCompetition.IsolatedGaps.history
#print axioms StructureCompetition.IsolatedGaps.payment_bound

-- Twice.lean
#print axioms StructureCompetition.IsolatedGaps.twice
#print axioms StructureCompetition.IsolatedGaps.two_gates
#print axioms StructureCompetition.IsolatedGaps.normalize_member
#print axioms StructureCompetition.IsolatedGaps.two_gates_covered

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
