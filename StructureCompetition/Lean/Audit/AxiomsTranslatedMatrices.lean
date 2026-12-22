module

public import StructureCompetition.TranslatedMatrices

-- Every public lemma and theorem in this chapter.

-- Aggregate.lean
#print axioms StructureCompetition.TranslatedMatrices.Entries.restrict
#print axioms StructureCompetition.TranslatedMatrices.aggregate_split
#print axioms StructureCompetition.TranslatedMatrices.aggregate_symm
#print axioms StructureCompetition.TranslatedMatrices.Entries.mul
#print axioms StructureCompetition.TranslatedMatrices.Entries.test
#print axioms StructureCompetition.TranslatedMatrices.aggregate_mul
#print axioms StructureCompetition.TranslatedMatrices.aggregate_pair

-- AlmostEverywhere.lean
#print axioms StructureCompetition.TranslatedMatrices.ae_vanishes
#print axioms StructureCompetition.TranslatedMatrices.quad_cont
#print axioms StructureCompetition.TranslatedMatrices.ae_psd

-- Annihilator.lean
#print axioms StructureCompetition.TranslatedMatrices.axis_left
#print axioms StructureCompetition.TranslatedMatrices.axis_right
#print axioms StructureCompetition.TranslatedMatrices.vec_ext
#print axioms StructureCompetition.TranslatedMatrices.row_dot
#print axioms StructureCompetition.TranslatedMatrices.row_zero
#print axioms StructureCompetition.TranslatedMatrices.row_perp
#print axioms StructureCompetition.TranslatedMatrices.perp_dual
#print axioms StructureCompetition.TranslatedMatrices.perp_expand
#print axioms StructureCompetition.TranslatedMatrices.corrected_perp

-- Columns.lean
#print axioms StructureCompetition.TranslatedMatrices.column_mem
#print axioms StructureCompetition.TranslatedMatrices.pivot_entry
#print axioms StructureCompetition.TranslatedMatrices.column_leads
#print axioms StructureCompetition.TranslatedMatrices.interpolate_mem
#print axioms StructureCompetition.TranslatedMatrices.interpolate_at
#print axioms StructureCompetition.TranslatedMatrices.interpolate_eq
#print axioms StructureCompetition.TranslatedMatrices.perp_iff

-- Common.lean
#print axioms StructureCompetition.TranslatedMatrices.zero_rank
#print axioms StructureCompetition.TranslatedMatrices.complementary
#print axioms StructureCompetition.TranslatedMatrices.zero_total
#print axioms StructureCompetition.TranslatedMatrices.common_support

-- Decay.lean
#print axioms StructureCompetition.TranslatedMatrices.quad_add
#print axioms StructureCompetition.TranslatedMatrices.Lower.add
#print axioms StructureCompetition.TranslatedMatrices.Lower.zero
#print axioms StructureCompetition.TranslatedMatrices.Lower.sum
#print axioms StructureCompetition.TranslatedMatrices.error_factor
#print axioms StructureCompetition.TranslatedMatrices.Lower.test

-- Endpoint.lean
#print axioms StructureCompetition.TranslatedMatrices.Endpoint.bad_symm
#print axioms StructureCompetition.TranslatedMatrices.Endpoint.extra_symm
#print axioms StructureCompetition.TranslatedMatrices.Endpoint.form_bad
#print axioms StructureCompetition.TranslatedMatrices.Endpoint.form_extra
#print axioms StructureCompetition.TranslatedMatrices.Endpoint.moved
#print axioms StructureCompetition.TranslatedMatrices.Endpoint.moved_bad
#print axioms StructureCompetition.TranslatedMatrices.Endpoint.bad_lower
#print axioms StructureCompetition.TranslatedMatrices.Endpoint.extra_lower
#print axioms StructureCompetition.TranslatedMatrices.Endpoint.bad_indefinite
#print axioms StructureCompetition.TranslatedMatrices.Endpoint.total_rank
#print axioms StructureCompetition.TranslatedMatrices.Endpoint.sharp

-- Entry.lean
#print axioms StructureCompetition.TranslatedMatrices.entry_low
#print axioms StructureCompetition.TranslatedMatrices.entry_limit

-- Highest.lean
#print axioms StructureCompetition.TranslatedMatrices.low_card
#print axioms StructureCompetition.TranslatedMatrices.factor_count
#print axioms StructureCompetition.TranslatedMatrices.outside_both
#print axioms StructureCompetition.TranslatedMatrices.isolate
#print axioms StructureCompetition.TranslatedMatrices.highest

-- Integral.lean
#print axioms StructureCompetition.TranslatedMatrices.consequences
#print axioms StructureCompetition.TranslatedMatrices.integral_mixture
#print axioms StructureCompetition.TranslatedMatrices.integral_rank_one

-- Interpretation.lean
#print axioms StructureCompetition.TranslatedMatrices.polynomial_coeff
#print axioms StructureCompetition.TranslatedMatrices.translated_high
#print axioms StructureCompetition.TranslatedMatrices.polynomial_translate
#print axioms StructureCompetition.TranslatedMatrices.shift_symm
#print axioms StructureCompetition.TranslatedMatrices.lower_psd
#print axioms StructureCompetition.TranslatedMatrices.lower_iff

-- Last.lean
#print axioms StructureCompetition.TranslatedMatrices.leading_ne
#print axioms StructureCompetition.TranslatedMatrices.last_entry
#print axioms StructureCompetition.TranslatedMatrices.last_limit

-- Leading.lean
#print axioms StructureCompetition.TranslatedMatrices.pivot_iff
#print axioms StructureCompetition.TranslatedMatrices.leading_pivot
#print axioms StructureCompetition.TranslatedMatrices.pivot_above
#print axioms StructureCompetition.TranslatedMatrices.read_injective
#print axioms StructureCompetition.TranslatedMatrices.read_surjective
#print axioms StructureCompetition.TranslatedMatrices.pivot_card

-- Lifts.lean
#print axioms StructureCompetition.TranslatedMatrices.Lift.zero
#print axioms StructureCompetition.TranslatedMatrices.Lift.add
#print axioms StructureCompetition.TranslatedMatrices.Lift.mul
#print axioms StructureCompetition.TranslatedMatrices.Lift.sub
#print axioms StructureCompetition.TranslatedMatrices.Lift.sum
#print axioms StructureCompetition.TranslatedMatrices.Lift.reduce
#print axioms StructureCompetition.TranslatedMatrices.Lift.raise

-- Mixed.lean
#print axioms StructureCompetition.TranslatedMatrices.mixed_entries
#print axioms StructureCompetition.TranslatedMatrices.vanishes

-- Mixture.lean
#print axioms StructureCompetition.TranslatedMatrices.summand
#print axioms StructureCompetition.TranslatedMatrices.finite_mixture
#print axioms StructureCompetition.TranslatedMatrices.mixture
#print axioms StructureCompetition.TranslatedMatrices.weighted_lower

-- Normalized.lean
#print axioms StructureCompetition.TranslatedMatrices.ratio_power
#print axioms StructureCompetition.TranslatedMatrices.normalized_term
#print axioms StructureCompetition.TranslatedMatrices.normalized_limit

-- Partial.lean
#print axioms StructureCompetition.TranslatedMatrices.Uniform.restrict
#print axioms StructureCompetition.TranslatedMatrices.aggregate_lower
#print axioms StructureCompetition.TranslatedMatrices.partial_conclusions

-- Pascal.lean
#print axioms StructureCompetition.TranslatedMatrices.pascal_mem
#print axioms StructureCompetition.TranslatedMatrices.bands_mono
#print axioms StructureCompetition.TranslatedMatrices.pascal_step
#print axioms StructureCompetition.TranslatedMatrices.bands_linear
#print axioms StructureCompetition.TranslatedMatrices.cutoff_mem
#print axioms StructureCompetition.TranslatedMatrices.cutoff_zero
#print axioms StructureCompetition.TranslatedMatrices.cutoff_ne

-- Polar.lean
#print axioms StructureCompetition.TranslatedMatrices.polar
#print axioms StructureCompetition.TranslatedMatrices.mixed_zero
#print axioms StructureCompetition.TranslatedMatrices.block_left
#print axioms StructureCompetition.TranslatedMatrices.block_right
#print axioms StructureCompetition.TranslatedMatrices.block_expand
#print axioms StructureCompetition.TranslatedMatrices.vanishes_of_block

-- Positive.lean
#print axioms StructureCompetition.TranslatedMatrices.pair_sub_left
#print axioms StructureCompetition.TranslatedMatrices.pair_add_left
#print axioms StructureCompetition.TranslatedMatrices.pair_add_right
#print axioms StructureCompetition.TranslatedMatrices.quad_replace
#print axioms StructureCompetition.TranslatedMatrices.positive
#print axioms StructureCompetition.TranslatedMatrices.test_zero

-- Rank.lean
#print axioms StructureCompetition.TranslatedMatrices.Vanishes.maps_into
#print axioms StructureCompetition.TranslatedMatrices.images_dim
#print axioms StructureCompetition.TranslatedMatrices.correction_mem
#print axioms StructureCompetition.TranslatedMatrices.Vanishes.support_le
#print axioms StructureCompetition.TranslatedMatrices.Vanishes.rank_bound
#print axioms StructureCompetition.TranslatedMatrices.Vanishes.support

-- Ray.lean
#print axioms StructureCompetition.TranslatedMatrices.support_entry
#print axioms StructureCompetition.TranslatedMatrices.rank_one_column
#print axioms StructureCompetition.TranslatedMatrices.rank_one_factor
#print axioms StructureCompetition.TranslatedMatrices.rank_one

-- Rayleigh.lean
#print axioms StructureCompetition.TranslatedMatrices.Endpoint.least_negative
#print axioms StructureCompetition.TranslatedMatrices.Endpoint.least_root
#print axioms StructureCompetition.TranslatedMatrices.Endpoint.square_error
#print axioms StructureCompetition.TranslatedMatrices.Endpoint.vector_sq
#print axioms StructureCompetition.TranslatedMatrices.Endpoint.exact_min
#print axioms StructureCompetition.TranslatedMatrices.Endpoint.least_tendsto
#print axioms StructureCompetition.TranslatedMatrices.Endpoint.least_asymptotic

-- RightInverse.lean
#print axioms StructureCompetition.TranslatedMatrices.blend_continuous
#print axioms StructureCompetition.TranslatedMatrices.blend_zero
#print axioms StructureCompetition.TranslatedMatrices.blend_system
#print axioms StructureCompetition.TranslatedMatrices.blend_lift
#print axioms StructureCompetition.TranslatedMatrices.right_inverse
#print axioms StructureCompetition.TranslatedMatrices.lift_match

-- Sharper.lean
#print axioms StructureCompetition.TranslatedMatrices.extra_match
#print axioms StructureCompetition.TranslatedMatrices.divided_error
#print axioms StructureCompetition.TranslatedMatrices.lower_adjusted
#print axioms StructureCompetition.TranslatedMatrices.positive_refined

-- Stretch.lean
#print axioms StructureCompetition.TranslatedMatrices.stretch_apply
#print axioms StructureCompetition.TranslatedMatrices.lift_pascal
#print axioms StructureCompetition.TranslatedMatrices.lift_poly

-- System.lean
#print axioms StructureCompetition.TranslatedMatrices.cardinal_entry
#print axioms StructureCompetition.TranslatedMatrices.cardinal_mem
#print axioms StructureCompetition.TranslatedMatrices.system_limit
#print axioms StructureCompetition.TranslatedMatrices.system_unit
#print axioms StructureCompetition.TranslatedMatrices.inverse_limit
#print axioms StructureCompetition.TranslatedMatrices.solve

-- Translation.lean
#print axioms StructureCompetition.TranslatedMatrices.support_rank
#print axioms StructureCompetition.TranslatedMatrices.move_zero
#print axioms StructureCompetition.TranslatedMatrices.pair_transpose
#print axioms StructureCompetition.TranslatedMatrices.pair_symm
#print axioms StructureCompetition.TranslatedMatrices.pair_shift
#print axioms StructureCompetition.TranslatedMatrices.pair_scale
#print axioms StructureCompetition.TranslatedMatrices.quad_scale
#print axioms StructureCompetition.TranslatedMatrices.pair_left_zero
#print axioms StructureCompetition.TranslatedMatrices.psd_iff
#print axioms StructureCompetition.TranslatedMatrices.actual_move

-- Vanishing.lean
#print axioms StructureCompetition.TranslatedMatrices.lift_vanishing
