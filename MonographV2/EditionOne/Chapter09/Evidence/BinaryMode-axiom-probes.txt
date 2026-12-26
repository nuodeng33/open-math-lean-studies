module

public import StructureCompetition.BinaryMode

-- Every public lemma and theorem in this chapter.

-- Adapted.lean
#print axioms StructureCompetition.BinaryMode.joined_pairs
#print axioms StructureCompetition.BinaryMode.orthogonal_axis
#print axioms StructureCompetition.BinaryMode.adapted_basis

-- Alignment.lean
#print axioms StructureCompetition.BinaryMode.overlap_basis
#print axioms StructureCompetition.BinaryMode.energy_sub
#print axioms StructureCompetition.BinaryMode.overlap_cycle
#print axioms StructureCompetition.BinaryMode.overlap_polar
#print axioms StructureCompetition.BinaryMode.projected_alignment

-- Area.lean
#print axioms StructureCompetition.BinaryMode.area_apply
#print axioms StructureCompetition.BinaryMode.area_null
#print axioms StructureCompetition.BinaryMode.area_symmetric
#print axioms StructureCompetition.BinaryMode.selfArea_diag
#print axioms StructureCompetition.BinaryMode.area_supported
#print axioms StructureCompetition.BinaryMode.kernel_orthogonal_zero
#print axioms StructureCompetition.BinaryMode.kernel_line

-- Augment.lean
#print axioms StructureCompetition.BinaryMode.extraRow_sq
#print axioms StructureCompetition.BinaryMode.augmented_bound
#print axioms StructureCompetition.BinaryMode.augmented_exact
#print axioms StructureCompetition.BinaryMode.augmented_reduce

-- Blocks.lean
#print axioms StructureCompetition.BinaryMode.pullRight_apply
#print axioms StructureCompetition.BinaryMode.stack_sq
#print axioms StructureCompetition.BinaryMode.split_axis

-- Completion.lean
#print axioms StructureCompetition.BinaryMode.completes_mono
#print axioms StructureCompetition.BinaryMode.completion_step
#print axioms StructureCompetition.BinaryMode.binary_completion
#print axioms StructureCompetition.BinaryMode.feasible_iff_completion

-- ComplexFrame.lean
#print axioms StructureCompetition.BinaryMode.unused_vector
#print axioms StructureCompetition.BinaryMode.rotation_skew
#print axioms StructureCompetition.BinaryMode.rotation_square
#print axioms StructureCompetition.BinaryMode.rotation_frame

-- Compress.lean
#print axioms StructureCompetition.BinaryMode.joint_sq
#print axioms StructureCompetition.BinaryMode.joint_inner
#print axioms StructureCompetition.BinaryMode.kernel_rank
#print axioms StructureCompetition.BinaryMode.joint_projection_bound
#print axioms StructureCompetition.BinaryMode.compress

-- Contacts.lean
#print axioms StructureCompetition.BinaryMode.slice_bound
#print axioms StructureCompetition.BinaryMode.tight_basis
#print axioms StructureCompetition.BinaryMode.aligned_defect
#print axioms StructureCompetition.BinaryMode.defect_identity
#print axioms StructureCompetition.BinaryMode.contact_iff

-- Core.lean
#print axioms StructureCompetition.BinaryMode.finrank_vec
#print axioms StructureCompetition.BinaryMode.finrank_domain
#print axioms StructureCompetition.BinaryMode.energy_basis
#print axioms StructureCompetition.BinaryMode.energy_nonneg
#print axioms StructureCompetition.BinaryMode.basis_at
#print axioms StructureCompetition.BinaryMode.continuous_energy
#print axioms StructureCompetition.BinaryMode.energy_smul
#print axioms StructureCompetition.BinaryMode.energy_zero_iff
#print axioms StructureCompetition.BinaryMode.frobenius_sq
#print axioms StructureCompetition.BinaryMode.frobenius_pos
#print axioms StructureCompetition.BinaryMode.in_unitPairs
#print axioms StructureCompetition.BinaryMode.unitPairs_nonempty
#print axioms StructureCompetition.BinaryMode.tests_compact
#print axioms StructureCompetition.BinaryMode.spectral_isGreatest
#print axioms StructureCompetition.BinaryMode.exists_contact
#print axioms StructureCompetition.BinaryMode.test_le
#print axioms StructureCompetition.BinaryMode.spectral_nonneg
#print axioms StructureCompetition.BinaryMode.spectral_le_iff

-- CubeFamily.lean
#print axioms StructureCompetition.BinaryMode.cube_family_apply
#print axioms StructureCompetition.BinaryMode.cube_family_sq
#print axioms StructureCompetition.BinaryMode.standard_apply
#print axioms StructureCompetition.BinaryMode.cube_family_energy
#print axioms StructureCompetition.BinaryMode.cube_curve_zero
#print axioms StructureCompetition.BinaryMode.cube_curve_analytic
#print axioms StructureCompetition.BinaryMode.cube_curve_energy

-- CubeProbe.lean
#print axioms StructureCompetition.BinaryMode.leaning_sq
#print axioms StructureCompetition.BinaryMode.cube_probe
#print axioms StructureCompetition.BinaryMode.cube_probe_bound
#print axioms StructureCompetition.BinaryMode.leaning_product

-- CubeWitness.lean
#print axioms StructureCompetition.BinaryMode.cube_curve_product
#print axioms StructureCompetition.BinaryMode.cube_curve_feasible
#print axioms StructureCompetition.BinaryMode.cube_witness

-- CubicDescent.lean
#print axioms StructureCompetition.BinaryMode.smooth_energy
#print axioms StructureCompetition.BinaryMode.smooth_radial
#print axioms StructureCompetition.BinaryMode.radial_improvement
#print axioms StructureCompetition.BinaryMode.cubic_descent

-- CubicSharp.lean
#print axioms StructureCompetition.BinaryMode.diagonal_energy_bound
#print axioms StructureCompetition.BinaryMode.diagonal_energy_lower
#print axioms StructureCompetition.BinaryMode.diagonal_gain_bound
#print axioms StructureCompetition.BinaryMode.exact_cubic_order

-- Defect.lean
#print axioms StructureCompetition.BinaryMode.saturated_inner
#print axioms StructureCompetition.BinaryMode.defect_linear
#print axioms StructureCompetition.BinaryMode.defect_formula

-- Diagonal.lean
#print axioms StructureCompetition.BinaryMode.standard_inner
#print axioms StructureCompetition.BinaryMode.diagonal_value
#print axioms StructureCompetition.BinaryMode.diagonal_entry
#print axioms StructureCompetition.BinaryMode.diagonal_spectral
#print axioms StructureCompetition.BinaryMode.diagonal_energy
#print axioms StructureCompetition.BinaryMode.diagonal_ne
#print axioms StructureCompetition.BinaryMode.diagonal_ratio
#print axioms StructureCompetition.BinaryMode.diagonal_nonglobal
#print axioms StructureCompetition.BinaryMode.stars_partition

-- Dimension.lean
#print axioms StructureCompetition.BinaryMode.two_rows
#print axioms StructureCompetition.BinaryMode.nonzero_leg
#print axioms StructureCompetition.BinaryMode.balanced_row
#print axioms StructureCompetition.BinaryMode.hidden_unit_bound
#print axioms StructureCompetition.BinaryMode.hidden_bound
#print axioms StructureCompetition.BinaryMode.tie_exists

-- Entry.lean
#print axioms StructureCompetition.BinaryMode.spectral_sq_le_energy
#print axioms StructureCompetition.BinaryMode.spectral_le_frobenius
#print axioms StructureCompetition.BinaryMode.spectral_sub_bound
#print axioms StructureCompetition.BinaryMode.entry_bound
#print axioms StructureCompetition.BinaryMode.entry_dist
#print axioms StructureCompetition.BinaryMode.entry_energy

-- Even.lean
#print axioms StructureCompetition.BinaryMode.quarterTurn_orthogonal
#print axioms StructureCompetition.BinaryMode.complexStructure_orthogonal
#print axioms StructureCompetition.BinaryMode.rectangular_orthogonal
#print axioms StructureCompetition.BinaryMode.ordinary_orthogonal

-- FloorComparison.lean
#print axioms StructureCompetition.BinaryMode.SkewSet.trace_floor
#print axioms StructureCompetition.BinaryMode.SkewSet.odd_residual
#print axioms StructureCompetition.BinaryMode.SkewSet.high_remainder

-- FrameEnergy.lean
#print axioms StructureCompetition.BinaryMode.bessel_sq
#print axioms StructureCompetition.BinaryMode.bessel_sq_left
#print axioms StructureCompetition.BinaryMode.energy_rows
#print axioms StructureCompetition.BinaryMode.energy_frame
#print axioms StructureCompetition.BinaryMode.energy_unit
#print axioms StructureCompetition.BinaryMode.kernel_frame

-- Frames.lean
#print axioms StructureCompetition.BinaryMode.dim_pair
#print axioms StructureCompetition.BinaryMode.combine_apply
#print axioms StructureCompetition.BinaryMode.binary_sq
#print axioms StructureCompetition.BinaryMode.combine_sq
#print axioms StructureCompetition.BinaryMode.combine_orthogonal

-- Global.lean
#print axioms StructureCompetition.BinaryMode.ratio_pos
#print axioms StructureCompetition.BinaryMode.global_is_local
#print axioms StructureCompetition.BinaryMode.global_iff_ratio
#print axioms StructureCompetition.BinaryMode.global_iff_energy
#print axioms StructureCompetition.BinaryMode.ordinary_classification
#print axioms StructureCompetition.BinaryMode.odd_classification
#print axioms StructureCompetition.BinaryMode.odd_contacts
#print axioms StructureCompetition.BinaryMode.perpendicular_unit
#print axioms StructureCompetition.BinaryMode.common_contact_factor

-- Gram.lean
#print axioms StructureCompetition.BinaryMode.gram_apply
#print axioms StructureCompetition.BinaryMode.gram_inner
#print axioms StructureCompetition.BinaryMode.offset_apply
#print axioms StructureCompetition.BinaryMode.offset_inner
#print axioms StructureCompetition.BinaryMode.offset_symm
#print axioms StructureCompetition.BinaryMode.offset_sq
#print axioms StructureCompetition.BinaryMode.offset_null
#print axioms StructureCompetition.BinaryMode.offset_inner_domain

-- HiddenLine.lean
#print axioms StructureCompetition.BinaryMode.hidden_line
#print axioms StructureCompetition.BinaryMode.hidden_projection
#print axioms StructureCompetition.BinaryMode.one_hidden

-- Interpolation.lean
#print axioms StructureCompetition.BinaryMode.frameMap_apply
#print axioms StructureCompetition.BinaryMode.frameMap_sq
#print axioms StructureCompetition.BinaryMode.frameMap_reconstruct
#print axioms StructureCompetition.BinaryMode.gram_interpolation

-- Kernel.lean
#print axioms StructureCompetition.BinaryMode.leg_injective
#print axioms StructureCompetition.BinaryMode.block_parts
#print axioms StructureCompetition.BinaryMode.kernel_product
#print axioms StructureCompetition.BinaryMode.missing_pair

-- KernelFloor.lean
#print axioms StructureCompetition.BinaryMode.SkewSet.weighted_floor
#print axioms StructureCompetition.BinaryMode.SkewSet.ordinary_cost
#print axioms StructureCompetition.BinaryMode.SkewSet.odd_cost

-- LargeOutput.lean
#print axioms StructureCompetition.BinaryMode.energy_improves
#print axioms StructureCompetition.BinaryMode.local_obstruction
#print axioms StructureCompetition.BinaryMode.large_improving_path
#print axioms StructureCompetition.BinaryMode.large_local_iff_global

-- Legs.lean
#print axioms StructureCompetition.BinaryMode.leg_apply
#print axioms StructureCompetition.BinaryMode.part_inner
#print axioms StructureCompetition.BinaryMode.part_apply
#print axioms StructureCompetition.BinaryMode.split_domain
#print axioms StructureCompetition.BinaryMode.row_smul
#print axioms StructureCompetition.BinaryMode.row_orthogonal
#print axioms StructureCompetition.BinaryMode.killed_D
#print axioms StructureCompetition.BinaryMode.killed_T

-- MetricPath.lean
#print axioms StructureCompetition.BinaryMode.same_frame_apply
#print axioms StructureCompetition.BinaryMode.metric_basis
#print axioms StructureCompetition.BinaryMode.metric_diff
#print axioms StructureCompetition.BinaryMode.metric_zero
#print axioms StructureCompetition.BinaryMode.metric_fixed
#print axioms StructureCompetition.BinaryMode.metric_diagonal
#print axioms StructureCompetition.BinaryMode.metric_norm
#print axioms StructureCompetition.BinaryMode.metric_energy

-- Mix.lean
#print axioms StructureCompetition.BinaryMode.local_slope
#print axioms StructureCompetition.BinaryMode.mix_zero
#print axioms StructureCompetition.BinaryMode.mix_continuous
#print axioms StructureCompetition.BinaryMode.mix_sq
#print axioms StructureCompetition.BinaryMode.mix_pair_bound

-- MixedBound.lean
#print axioms StructureCompetition.BinaryMode.remaining_nonneg
#print axioms StructureCompetition.BinaryMode.axis_gap
#print axioms StructureCompetition.BinaryMode.mixed_on_axis
#print axioms StructureCompetition.BinaryMode.mixed_bound

-- Moment.lean
#print axioms StructureCompetition.BinaryMode.moment_basis
#print axioms StructureCompetition.BinaryMode.energy_expand
#print axioms StructureCompetition.BinaryMode.replace_inner
#print axioms StructureCompetition.BinaryMode.moment_rank_one
#print axioms StructureCompetition.BinaryMode.moment_replace

-- Nearest.lean
#print axioms StructureCompetition.BinaryMode.rawRay_ne
#print axioms StructureCompetition.BinaryMode.ray_norm
#print axioms StructureCompetition.BinaryMode.ray_inner
#print axioms StructureCompetition.BinaryMode.projection_test
#print axioms StructureCompetition.BinaryMode.nearest_family
#print axioms StructureCompetition.BinaryMode.unit_distance

-- Normalize.lean
#print axioms StructureCompetition.BinaryMode.spectral_scale
#print axioms StructureCompetition.BinaryMode.spectral_normalized
#print axioms StructureCompetition.BinaryMode.normalized_maximum
#print axioms StructureCompetition.BinaryMode.maximum_tie
#print axioms StructureCompetition.BinaryMode.global_of_normalized

-- OddAxis.lean
#print axioms StructureCompetition.BinaryMode.SkewSet.axis_choice

-- OddBound.lean
#print axioms StructureCompetition.BinaryMode.pencil_apply
#print axioms StructureCompetition.BinaryMode.odd_det
#print axioms StructureCompetition.BinaryMode.singular_direction
#print axioms StructureCompetition.BinaryMode.zero_product
#print axioms StructureCompetition.BinaryMode.odd_energy_le
#print axioms StructureCompetition.BinaryMode.capacity_pos
#print axioms StructureCompetition.BinaryMode.energy_capacity
#print axioms StructureCompetition.BinaryMode.ratio_sq
#print axioms StructureCompetition.BinaryMode.lower_bound

-- OddClamp.lean
#print axioms StructureCompetition.BinaryMode.SkewSet.odd_clamp
#print axioms StructureCompetition.BinaryMode.defect_energy
#print axioms StructureCompetition.BinaryMode.defect_global

-- OddModel.lean
#print axioms StructureCompetition.BinaryMode.oddTurn_orthogonal
#print axioms StructureCompetition.BinaryMode.oddTurn_sq
#print axioms StructureCompetition.BinaryMode.axis_unit
#print axioms StructureCompetition.BinaryMode.oddSlice_orthogonal
#print axioms StructureCompetition.BinaryMode.oddSlice_sq
#print axioms StructureCompetition.BinaryMode.oddTensor_sq

-- OddWitness.lean
#print axioms StructureCompetition.BinaryMode.SkewSet.kernel_perp
#print axioms StructureCompetition.BinaryMode.SkewSet.free_unit
#print axioms StructureCompetition.BinaryMode.SkewSet.odd_remainder

-- Orbit.lean
#print axioms StructureCompetition.BinaryMode.complex_conjugate
#print axioms StructureCompetition.BinaryMode.odd_single_orbit
#print axioms StructureCompetition.BinaryMode.oddTensor_local
#print axioms StructureCompetition.BinaryMode.odd_representative

-- OrbitLaw.lean
#print axioms StructureCompetition.BinaryMode.orbit_energy
#print axioms StructureCompetition.BinaryMode.orbit_spectral
#print axioms StructureCompetition.BinaryMode.orbit_local
#print axioms StructureCompetition.BinaryMode.odd_orbit_iff
#print axioms StructureCompetition.BinaryMode.model_contacts

-- OrdinaryStability.lean
#print axioms StructureCompetition.BinaryMode.whole_of_spectral
#print axioms StructureCompetition.BinaryMode.plane_count
#print axioms StructureCompetition.BinaryMode.ordinary_stability

-- OtherColumn.lean
#print axioms StructureCompetition.BinaryMode.chosen_expands
#print axioms StructureCompetition.BinaryMode.pure_row
#print axioms StructureCompetition.BinaryMode.other_column

-- Parity.lean
#print axioms StructureCompetition.BinaryMode.complement_complex
#print axioms StructureCompetition.BinaryMode.partial_odd

-- PartialComplex.lean
#print axioms StructureCompetition.BinaryMode.partial_skew
#print axioms StructureCompetition.BinaryMode.exceptional_slices

-- PolarRow.lean
#print axioms StructureCompetition.BinaryMode.contact_inner_first
#print axioms StructureCompetition.BinaryMode.contact_inner_second
#print axioms StructureCompetition.BinaryMode.mixedRow_apply
#print axioms StructureCompetition.BinaryMode.binary_frame
#print axioms StructureCompetition.BinaryMode.mixed_factor

-- Projection.lean
#print axioms StructureCompetition.BinaryMode.domain_inner_smul
#print axioms StructureCompetition.BinaryMode.domain_inner_sq
#print axioms StructureCompetition.BinaryMode.pure_apply
#print axioms StructureCompetition.BinaryMode.rankOne_unit
#print axioms StructureCompetition.BinaryMode.projection_identity
#print axioms StructureCompetition.BinaryMode.cone_lower
#print axioms StructureCompetition.BinaryMode.contact_distance
#print axioms StructureCompetition.BinaryMode.nearest_iff_energy
#print axioms StructureCompetition.BinaryMode.nearest_projection
#print axioms StructureCompetition.BinaryMode.nearest_iff_contact

-- Quadratic.lean
#print axioms StructureCompetition.BinaryMode.spectral_product_bound
#print axioms StructureCompetition.BinaryMode.discriminant_bound
#print axioms StructureCompetition.BinaryMode.deficit_cauchy
#print axioms StructureCompetition.BinaryMode.remove_saturated

-- Qualitative.lean
#print axioms StructureCompetition.BinaryMode.third_energy
#print axioms StructureCompetition.BinaryMode.maximum_energy
#print axioms StructureCompetition.BinaryMode.local_iff_global
#print axioms StructureCompetition.BinaryMode.local_iff_value
#print axioms StructureCompetition.BinaryMode.local_ordinary
#print axioms StructureCompetition.BinaryMode.local_exceptional
#print axioms StructureCompetition.BinaryMode.binary_mode

-- RankTwo.lean
#print axioms StructureCompetition.BinaryMode.global_rank_two
#print axioms StructureCompetition.BinaryMode.missing_row
#print axioms StructureCompetition.BinaryMode.missing_row_bound

-- RateBasics.lean
#print axioms StructureCompetition.BinaryMode.frobenius_scale
#print axioms StructureCompetition.BinaryMode.ratio_scale
#print axioms StructureCompetition.BinaryMode.spectral_le_operator
#print axioms StructureCompetition.BinaryMode.frobenius_operator
#print axioms StructureCompetition.BinaryMode.curve_bound
#print axioms StructureCompetition.BinaryMode.ratio_gain
#print axioms StructureCompetition.BinaryMode.curve_budget

-- ReplaceRow.lean
#print axioms StructureCompetition.BinaryMode.row_inner
#print axioms StructureCompetition.BinaryMode.inner_row
#print axioms StructureCompetition.BinaryMode.replace_self
#print axioms StructureCompetition.BinaryMode.continuous_replace
#print axioms StructureCompetition.BinaryMode.replace_sq
#print axioms StructureCompetition.BinaryMode.replace_energy

-- Residual.lean
#print axioms StructureCompetition.BinaryMode.perpendicular_remainder
#print axioms StructureCompetition.BinaryMode.remainder_image
#print axioms StructureCompetition.BinaryMode.remainder_sq
#print axioms StructureCompetition.BinaryMode.remainder_inner

-- ResidualFloor.lean
#print axioms StructureCompetition.BinaryMode.legs_norm
#print axioms StructureCompetition.BinaryMode.offset_norm
#print axioms StructureCompetition.BinaryMode.SkewSet.free_parts
#print axioms StructureCompetition.BinaryMode.SkewSet.free_offset
#print axioms StructureCompetition.BinaryMode.SkewSet.free_floor
#print axioms StructureCompetition.BinaryMode.SkewSet.free_zero

-- Retain.lean
#print axioms StructureCompetition.BinaryMode.adjust_perp
#print axioms StructureCompetition.BinaryMode.split_rescaling_sq
#print axioms StructureCompetition.BinaryMode.retain_overlap
#print axioms StructureCompetition.BinaryMode.retain

-- Saturation.lean
#print axioms StructureCompetition.BinaryMode.normalized
#print axioms StructureCompetition.BinaryMode.product_norm_formula
#print axioms StructureCompetition.BinaryMode.norm_on_product
#print axioms StructureCompetition.BinaryMode.energy_products
#print axioms StructureCompetition.BinaryMode.energy_deficit
#print axioms StructureCompetition.BinaryMode.deficit_nonneg
#print axioms StructureCompetition.BinaryMode.indexed_deficit
#print axioms StructureCompetition.BinaryMode.product_deficit
#print axioms StructureCompetition.BinaryMode.energy_le
#print axioms StructureCompetition.BinaryMode.spectral_pos
#print axioms StructureCompetition.BinaryMode.energy_eq_iff
#print axioms StructureCompetition.BinaryMode.orthogonal_iff
#print axioms StructureCompetition.BinaryMode.orthogonal_spectral

-- ScaleFrame.lean
#print axioms StructureCompetition.BinaryMode.adjust_apply
#print axioms StructureCompetition.BinaryMode.adjust_at
#print axioms StructureCompetition.BinaryMode.adjust_orth
#print axioms StructureCompetition.BinaryMode.adjust_fixed
#print axioms StructureCompetition.BinaryMode.adjust_image_inner
#print axioms StructureCompetition.BinaryMode.adjust_image_sq
#print axioms StructureCompetition.BinaryMode.overlap_adjust

-- Sharp.lean
#print axioms StructureCompetition.BinaryMode.oddTensor_spectral
#print axioms StructureCompetition.BinaryMode.oddTensor_energy
#print axioms StructureCompetition.BinaryMode.capacity_attained
#print axioms StructureCompetition.BinaryMode.ratio_attained

-- SharpStability.lean
#print axioms StructureCompetition.BinaryMode.tilted_row
#print axioms StructureCompetition.BinaryMode.tilted_floor
#print axioms StructureCompetition.BinaryMode.tilted_rank_bound
#print axioms StructureCompetition.BinaryMode.stability_example
#print axioms StructureCompetition.BinaryMode.sharp_stability

-- SingularFrame.lean
#print axioms StructureCompetition.BinaryMode.orthogonal_image_basis
#print axioms StructureCompetition.BinaryMode.complete_columns
#print axioms StructureCompetition.BinaryMode.singular_frame

-- SkewAxes.lean
#print axioms StructureCompetition.BinaryMode.twins_card
#print axioms StructureCompetition.BinaryMode.SkewSet.nonneg
#print axioms StructureCompetition.BinaryMode.SkewSet.le_one
#print axioms StructureCompetition.BinaryMode.SkewSet.lower_value
#print axioms StructureCompetition.BinaryMode.SkewSet.right_orthonormal
#print axioms StructureCompetition.BinaryMode.SkewSet.left_orthonormal
#print axioms StructureCompetition.BinaryMode.SkewSet.k_right
#print axioms StructureCompetition.BinaryMode.SkewSet.k_left
#print axioms StructureCompetition.BinaryMode.SkewSet.cost_nonneg
#print axioms StructureCompetition.BinaryMode.SkewSet.cost_bound
#print axioms StructureCompetition.BinaryMode.SkewSet.cost_pair
#print axioms StructureCompetition.BinaryMode.SkewSet.rest_left
#print axioms StructureCompetition.BinaryMode.SkewSet.rest_right

-- SkewBlock.lean
#print axioms StructureCompetition.BinaryMode.dcomm
#print axioms StructureCompetition.BinaryMode.dadd
#print axioms StructureCompetition.BinaryMode.dsub
#print axioms StructureCompetition.BinaryMode.dsmul_right
#print axioms StructureCompetition.BinaryMode.dpolar
#print axioms StructureCompetition.BinaryMode.same_leg_zero
#print axioms StructureCompetition.BinaryMode.same_vector_zero
#print axioms StructureCompetition.BinaryMode.upperBlock_inner
#print axioms StructureCompetition.BinaryMode.upperBlock_alt
#print axioms StructureCompetition.BinaryMode.skew_of_alt
#print axioms StructureCompetition.BinaryMode.same_leg_part
#print axioms StructureCompetition.BinaryMode.block_one
#print axioms StructureCompetition.BinaryMode.block_zero
#print axioms StructureCompetition.BinaryMode.cube_null

-- SkewBuild.lean
#print axioms StructureCompetition.BinaryMode.cons_ortho
#print axioms StructureCompetition.BinaryMode.SkewSet.expand
#print axioms StructureCompetition.BinaryMode.select_planes
#print axioms StructureCompetition.BinaryMode.SkewSet.last_line

-- SkewMax.lean
#print axioms StructureCompetition.BinaryMode.operator_contact
#print axioms StructureCompetition.BinaryMode.skew_plane

-- SkewSet.lean
#print axioms StructureCompetition.BinaryMode.perpendicular_union
#print axioms StructureCompetition.BinaryMode.mem_outside
#print axioms StructureCompetition.BinaryMode.outside_rank
#print axioms StructureCompetition.BinaryMode.SkewSet.rest_iff
#print axioms StructureCompetition.BinaryMode.SkewSet.rest_rank
#print axioms StructureCompetition.BinaryMode.SkewSet.stays

-- Squeeze.lean
#print axioms StructureCompetition.BinaryMode.squeeze_apply
#print axioms StructureCompetition.BinaryMode.squeeze_silent
#print axioms StructureCompetition.BinaryMode.squeeze_moment_zero
#print axioms StructureCompetition.BinaryMode.offset_D
#print axioms StructureCompetition.BinaryMode.squeeze_inner
#print axioms StructureCompetition.BinaryMode.omitted_fixed

-- Stability.lean
#print axioms StructureCompetition.BinaryMode.odd_stability
#print axioms StructureCompetition.BinaryMode.stability_nine
#print axioms StructureCompetition.BinaryMode.stability

-- StarBound.lean
#print axioms StructureCompetition.BinaryMode.star_bound

-- Stationarity.lean
#print axioms StructureCompetition.BinaryMode.controlled_feasible
#print axioms StructureCompetition.BinaryMode.whole_energy
#print axioms StructureCompetition.BinaryMode.swap_continuous
#print axioms StructureCompetition.BinaryMode.swap_zero
#print axioms StructureCompetition.BinaryMode.swap_controlled
#print axioms StructureCompetition.BinaryMode.swap_diff
#print axioms StructureCompetition.BinaryMode.swap_gain
#print axioms StructureCompetition.BinaryMode.row_order
#print axioms StructureCompetition.BinaryMode.swap_tie

-- Supported.lean
#print axioms StructureCompetition.BinaryMode.supported_silent
#print axioms StructureCompetition.BinaryMode.metric_feasible
#print axioms StructureCompetition.BinaryMode.supported_deformation

-- Tangent.lean
#print axioms StructureCompetition.BinaryMode.path_control
#print axioms StructureCompetition.BinaryMode.silent_maximum
#print axioms StructureCompetition.BinaryMode.silent_total

-- ThirdOrder.lean
#print axioms StructureCompetition.BinaryMode.maximum_third
#print axioms StructureCompetition.BinaryMode.third_lower
#print axioms StructureCompetition.BinaryMode.third_odd

-- TieScalar.lean
#print axioms StructureCompetition.BinaryMode.tied_rescale
#print axioms StructureCompetition.BinaryMode.tied_cross
#print axioms StructureCompetition.BinaryMode.tie_scalar

-- TieVariation.lean
#print axioms StructureCompetition.BinaryMode.mixed_diagonal
#print axioms StructureCompetition.BinaryMode.tie_quadratic
#print axioms StructureCompetition.BinaryMode.all_tied

-- Ties.lean
#print axioms StructureCompetition.BinaryMode.offset_row_D
#print axioms StructureCompetition.BinaryMode.hidden_square
#print axioms StructureCompetition.BinaryMode.hidden_image
#print axioms StructureCompetition.BinaryMode.chosen_image
#print axioms StructureCompetition.BinaryMode.normalize_tied
#print axioms StructureCompetition.BinaryMode.paired_ties

-- Tilted.lean
#print axioms StructureCompetition.BinaryMode.tilted_apply
#print axioms StructureCompetition.BinaryMode.tilted_inner
#print axioms StructureCompetition.BinaryMode.three_sq
#print axioms StructureCompetition.BinaryMode.tilted_product
#print axioms StructureCompetition.BinaryMode.tilted_spectral
#print axioms StructureCompetition.BinaryMode.tilted_energy

-- TwinClamp.lean
#print axioms StructureCompetition.BinaryMode.SkewSet.cancel_plane
#print axioms StructureCompetition.BinaryMode.SkewSet.boost_le
#print axioms StructureCompetition.BinaryMode.SkewSet.boost_cost
#print axioms StructureCompetition.BinaryMode.SkewSet.boost_cancel
#print axioms StructureCompetition.BinaryMode.SkewSet.clamp

-- TwinEigen.lean
#print axioms StructureCompetition.BinaryMode.cross_alt
#print axioms StructureCompetition.BinaryMode.joint_offset
#print axioms StructureCompetition.BinaryMode.cross_contraction
#print axioms StructureCompetition.BinaryMode.SkewSet.off_left
#print axioms StructureCompetition.BinaryMode.SkewSet.off_right
#print axioms StructureCompetition.BinaryMode.SkewSet.high_offset
#print axioms StructureCompetition.BinaryMode.SkewSet.low_offset
#print axioms StructureCompetition.BinaryMode.SkewSet.high_eigen
#print axioms StructureCompetition.BinaryMode.SkewSet.low_eigen
#print axioms StructureCompetition.BinaryMode.SkewSet.low_sum

-- TwinFrame.lean
#print axioms StructureCompetition.BinaryMode.half_root_sq
#print axioms StructureCompetition.BinaryMode.half_root_pos
#print axioms StructureCompetition.BinaryMode.twin_orthogonal
#print axioms StructureCompetition.BinaryMode.twin_perp
#print axioms StructureCompetition.BinaryMode.twin_difference
#print axioms StructureCompetition.BinaryMode.SkewSet.frames
