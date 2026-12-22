module

public import StructureCompetition.PencilSelection

-- Every public lemma and theorem in this chapter.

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

-- Directional.lean
#print axioms StructureCompetition.PencilSelection.separated_old
#print axioms StructureCompetition.PencilSelection.restore_directions
#print axioms StructureCompetition.PencilSelection.keepsLower_of_selects
#print axioms StructureCompetition.PencilSelection.selected_high
#print axioms StructureCompetition.PencilSelection.selected_six
#print axioms StructureCompetition.PencilSelection.lower_supplies_seven
#print axioms StructureCompetition.PencilSelection.lower_product_output

-- Families.lean
#print axioms StructureCompetition.PencilSelection.starting_limit
#print axioms StructureCompetition.PencilSelection.retained_limit
#print axioms StructureCompetition.PencilSelection.marked_limit
#print axioms StructureCompetition.PencilSelection.starting_distribution
#print axioms StructureCompetition.PencilSelection.retained_distribution
#print axioms StructureCompetition.PencilSelection.marked_distribution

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

-- Low.lean
#print axioms StructureCompetition.PencilSelection.oneProduct_mono
#print axioms StructureCompetition.PencilSelection.program_extend
#print axioms StructureCompetition.PencilSelection.low_mem
#print axioms StructureCompetition.PencilSelection.low_iff
#print axioms StructureCompetition.PencilSelection.low_bounded
#print axioms StructureCompetition.PencilSelection.high_preserved
#print axioms StructureCompetition.PencilSelection.low_product
#print axioms StructureCompetition.PencilSelection.high_product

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

-- Polar.lean
#print axioms StructureCompetition.PencilSelection.solve_polar
#print axioms StructureCompetition.PencilSelection.polar_surjective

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

-- Simultaneous.lean
#print axioms StructureCompetition.PencilSelection.symmetric_mark
#print axioms StructureCompetition.PencilSelection.symmetric_pair
#print axioms StructureCompetition.PencilSelection.corrected_plane
#print axioms StructureCompetition.PencilSelection.simultaneously_three
#print axioms StructureCompetition.PencilSelection.simultaneously_seven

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
