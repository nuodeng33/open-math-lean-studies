module

public import StructureCompetition.BinaryForms

-- Every public lemma and theorem in this chapter.

-- Adjacent.lean
#print axioms StructureCompetition.BinaryForms.choose_strict
#print axioms StructureCompetition.BinaryForms.adjacent_gap
#print axioms StructureCompetition.BinaryForms.slot_nonneg
#print axioms StructureCompetition.BinaryForms.slot_sum
#print axioms StructureCompetition.BinaryForms.shifted_slot

-- AdjacentSigns.lean
#print axioms StructureCompetition.BinaryForms.Lift.neighbor
#print axioms StructureCompetition.BinaryForms.Lift.skip
#print axioms StructureCompetition.BinaryForms.Lift.wrap
#print axioms StructureCompetition.BinaryForms.penultimate
#print axioms StructureCompetition.BinaryForms.last_extends
#print axioms StructureCompetition.BinaryForms.adjacent_products

-- Alternation.lean
#print axioms StructureCompetition.BinaryForms.sin_pos_chart
#print axioms StructureCompetition.BinaryForms.kernel_deriv_ne
#print axioms StructureCompetition.BinaryForms.kernel_flip
#print axioms StructureCompetition.BinaryForms.uniform_sign

-- Angular.lean
#print axioms StructureCompetition.BinaryForms.trace_smooth
#print axioms StructureCompetition.BinaryForms.rotor_eval
#print axioms StructureCompetition.BinaryForms.affine_derivative
#print axioms StructureCompetition.BinaryForms.cos_nonzero_dense
#print axioms StructureCompetition.BinaryForms.trace_derivative
#print axioms StructureCompetition.BinaryForms.contact_stationary
#print axioms StructureCompetition.BinaryForms.rotor_ne_zero

-- Annihilator.lean
#print axioms StructureCompetition.BinaryForms.kernel_value
#print axioms StructureCompetition.BinaryForms.kernel_insert
#print axioms StructureCompetition.BinaryForms.kernel_derivative
#print axioms StructureCompetition.BinaryForms.kernel_at
#print axioms StructureCompetition.BinaryForms.stage_form
#print axioms StructureCompetition.BinaryForms.stage_start
#print axioms StructureCompetition.BinaryForms.stage_step
#print axioms StructureCompetition.BinaryForms.stage_finish

-- AxesExclude.lean
#print axioms StructureCompetition.BinaryForms.axis_ne
#print axioms StructureCompetition.BinaryForms.cross_form
#print axioms StructureCompetition.BinaryForms.cross_ne
#print axioms StructureCompetition.BinaryForms.cross_trace
#print axioms StructureCompetition.BinaryForms.cross_feasible
#print axioms StructureCompetition.BinaryForms.two_not_maximal

-- Balance.lean
#print axioms StructureCompetition.BinaryForms.trace_neg
#print axioms StructureCompetition.BinaryForms.Support.neg
#print axioms StructureCompetition.BinaryForms.radial_support
#print axioms StructureCompetition.BinaryForms.LocalMaximum.balanced
#print axioms StructureCompetition.BinaryForms.LocalMinimum.balanced
#print axioms StructureCompetition.BinaryForms.Support.read_weight
#print axioms StructureCompetition.BinaryForms.Support.unique

-- Basis.lean
#print axioms StructureCompetition.BinaryForms.cardinal_forms
#print axioms StructureCompetition.BinaryForms.finite_bound

-- Bombieri.lean
#print axioms StructureCompetition.BinaryForms.pair_comm
#print axioms StructureCompetition.BinaryForms.pair_add
#print axioms StructureCompetition.BinaryForms.pair_add_right
#print axioms StructureCompetition.BinaryForms.pair_sub
#print axioms StructureCompetition.BinaryForms.pair_sub_right
#print axioms StructureCompetition.BinaryForms.pair_scale
#print axioms StructureCompetition.BinaryForms.pair_scale_right
#print axioms StructureCompetition.BinaryForms.energy_eq
#print axioms StructureCompetition.BinaryForms.energy_nonneg
#print axioms StructureCompetition.BinaryForms.weight_pos
#print axioms StructureCompetition.BinaryForms.energy_zero_iff
#print axioms StructureCompetition.BinaryForms.energy_pos
#print axioms StructureCompetition.BinaryForms.bombieri_sq
#print axioms StructureCompetition.BinaryForms.bombieri_pos
#print axioms StructureCompetition.BinaryForms.energy_scale
#print axioms StructureCompetition.BinaryForms.energy_step
#print axioms StructureCompetition.BinaryForms.energy_difference

-- Changes.lean
#print axioms StructureCompetition.BinaryForms.gap_last
#print axioms StructureCompetition.BinaryForms.change_mem
#print axioms StructureCompetition.BinaryForms.change_card
#print axioms StructureCompetition.BinaryForms.change_last

-- Circle.lean
#print axioms StructureCompetition.BinaryForms.vertical_mem
#print axioms StructureCompetition.BinaryForms.period_mem
#print axioms StructureCompetition.BinaryForms.projective_angle
#print axioms StructureCompetition.BinaryForms.angle_value
#print axioms StructureCompetition.BinaryForms.trace_continuous
#print axioms StructureCompetition.BinaryForms.values_compact
#print axioms StructureCompetition.BinaryForms.spectral_max
#print axioms StructureCompetition.BinaryForms.hom_le
#print axioms StructureCompetition.BinaryForms.trace_le
#print axioms StructureCompetition.BinaryForms.spectral_contact
#print axioms StructureCompetition.BinaryForms.spectral_le_iff
#print axioms StructureCompetition.BinaryForms.spectral_nonneg
#print axioms StructureCompetition.BinaryForms.spectral_le_bombieri

-- Classification.lean
#print axioms StructureCompetition.BinaryForms.wave_global
#print axioms StructureCompetition.BinaryForms.global_iff
#print axioms StructureCompetition.BinaryForms.radial_class
#print axioms StructureCompetition.BinaryForms.local_iff
#print axioms StructureCompetition.BinaryForms.local_nonglobal_iff
#print axioms StructureCompetition.BinaryForms.ratio_classification
#print axioms StructureCompetition.BinaryForms.sharp_energy
#print axioms StructureCompetition.BinaryForms.sharp_energy_iff
#print axioms StructureCompetition.BinaryForms.sharp_ratio

-- Commutator.lean
#print axioms StructureCompetition.BinaryForms.rotor_deriv
#print axioms StructureCompetition.BinaryForms.sweep_sum
#print axioms StructureCompetition.BinaryForms.sweep_derivative
#print axioms StructureCompetition.BinaryForms.add_mixtures
#print axioms StructureCompetition.BinaryForms.blend_form
#print axioms StructureCompetition.BinaryForms.sweep_blend

-- Compact.lean
#print axioms StructureCompetition.BinaryForms.trial_zero
#print axioms StructureCompetition.BinaryForms.trial_form
#print axioms StructureCompetition.BinaryForms.trace_trial
#print axioms StructureCompetition.BinaryForms.trial_continuous
#print axioms StructureCompetition.BinaryForms.compact_bound
#print axioms StructureCompetition.BinaryForms.inactive_bound

-- Compare.lean
#print axioms StructureCompetition.BinaryForms.small_intermediate
#print axioms StructureCompetition.BinaryForms.RotationAt.bound
#print axioms StructureCompetition.BinaryForms.Compares.bound

-- Constraint.lean
#print axioms StructureCompetition.BinaryForms.double_plus_one
#print axioms StructureCompetition.BinaryForms.constraint_form
#print axioms StructureCompetition.BinaryForms.trace_square
#print axioms StructureCompetition.BinaryForms.constraint_value
#print axioms StructureCompetition.BinaryForms.constraint_derivative
#print axioms StructureCompetition.BinaryForms.constraint_order

-- Core.lean
#print axioms StructureCompetition.BinaryForms.Form.coeff_zero
#print axioms StructureCompetition.BinaryForms.Form.add
#print axioms StructureCompetition.BinaryForms.Form.sub
#print axioms StructureCompetition.BinaryForms.Form.scale
#print axioms StructureCompetition.BinaryForms.Form.mul
#print axioms StructureCompetition.BinaryForms.Form.pow
#print axioms StructureCompetition.BinaryForms.Form.weaken
#print axioms StructureCompetition.BinaryForms.hom_scale
#print axioms StructureCompetition.BinaryForms.hom_affine
#print axioms StructureCompetition.BinaryForms.hom_one
#print axioms StructureCompetition.BinaryForms.hom_vertical
#print axioms StructureCompetition.BinaryForms.hom_mul
#print axioms StructureCompetition.BinaryForms.form_ext

-- CountFrequency.lean
#print axioms StructureCompetition.BinaryForms.separation_sum
#print axioms StructureCompetition.BinaryForms.frequency_lower
#print axioms StructureCompetition.BinaryForms.frequency_upper

-- Coupled.lean
#print axioms StructureCompetition.BinaryForms.LocalMaximum.coupled
#print axioms StructureCompetition.BinaryForms.quadratic_pair

-- Critical.lean
#print axioms StructureCompetition.BinaryForms.LocalMaximum.simple_affine
#print axioms StructureCompetition.BinaryForms.LocalMaximum.nodup
#print axioms StructureCompetition.BinaryForms.arctan_roots
#print axioms StructureCompetition.BinaryForms.all_directions
#print axioms StructureCompetition.BinaryForms.LocalMaximum.critical_count
#print axioms StructureCompetition.BinaryForms.simple_vertical
#print axioms StructureCompetition.BinaryForms.LocalMaximum.critical_simple

-- Crossing.lean
#print axioms StructureCompetition.BinaryForms.Crosses.zero
#print axioms StructureCompetition.BinaryForms.Crosses.derivative_nonpos
#print axioms StructureCompetition.BinaryForms.trace_analytic
#print axioms StructureCompetition.BinaryForms.contact_crosses
#print axioms StructureCompetition.BinaryForms.inward_at_contact

-- CubicAxis.lean
#print axioms StructureCompetition.BinaryForms.bisector_form
#print axioms StructureCompetition.BinaryForms.bisector_value
#print axioms StructureCompetition.BinaryForms.signed_square
#print axioms StructureCompetition.BinaryForms.along_square
#print axioms StructureCompetition.BinaryForms.along_bound
#print axioms StructureCompetition.BinaryForms.bisector_energy
#print axioms StructureCompetition.BinaryForms.bisector_pair
#print axioms StructureCompetition.BinaryForms.two_energy
#print axioms StructureCompetition.BinaryForms.cubic_axis_value

-- CubicExclude.lean
#print axioms StructureCompetition.BinaryForms.cubic_improvement
#print axioms StructureCompetition.BinaryForms.cubic_not_maximal
#print axioms StructureCompetition.BinaryForms.Support.large

-- CubicPath.lean
#print axioms StructureCompetition.BinaryForms.cubic_start
#print axioms StructureCompetition.BinaryForms.cubic_form
#print axioms StructureCompetition.BinaryForms.cubic_safe
#print axioms StructureCompetition.BinaryForms.cubic_feasible
#print axioms StructureCompetition.BinaryForms.cubic_energy
#print axioms StructureCompetition.BinaryForms.cubic_distance

-- Cuts.lean
#print axioms StructureCompetition.BinaryForms.sineProduct_pos
#print axioms StructureCompetition.BinaryForms.transfer_sign
#print axioms StructureCompetition.BinaryForms.internal_cuts

-- Definiteness.lean
#print axioms StructureCompetition.BinaryForms.sin_ne_of_chart
#print axioms StructureCompetition.BinaryForms.span_plane
#print axioms StructureCompetition.BinaryForms.even_definite
#print axioms StructureCompetition.BinaryForms.sineProduct_cons
#print axioms StructureCompetition.BinaryForms.RootMass.test

-- Determinant.lean
#print axioms StructureCompetition.BinaryForms.expand_quadratic
#print axioms StructureCompetition.BinaryForms.determinant_identity
#print axioms StructureCompetition.BinaryForms.independent_gap
#print axioms StructureCompetition.BinaryForms.nonreal_gap

-- Directional.lean
#print axioms StructureCompetition.BinaryForms.Form.as_mixture
#print axioms StructureCompetition.BinaryForms.sweep_mixture
#print axioms StructureCompetition.BinaryForms.sweep_representable
#print axioms StructureCompetition.BinaryForms.RootMass.root
#print axioms StructureCompetition.BinaryForms.RootMass.degree

-- Double.lean
#print axioms StructureCompetition.BinaryForms.double_zero_rotation
#print axioms StructureCompetition.BinaryForms.LocalMaximum.no_double_zero
#print axioms StructureCompetition.BinaryForms.padded_square

-- EqualSigns.lean
#print axioms StructureCompetition.BinaryForms.shared_contacts
#print axioms StructureCompetition.BinaryForms.Support.equal_signs

-- ExcludePair.lean
#print axioms StructureCompetition.BinaryForms.quadratic_nonzero
#print axioms StructureCompetition.BinaryForms.complementary_squares
#print axioms StructureCompetition.BinaryForms.LocalMaximum.exclude_pair

-- Existence.lean
#print axioms StructureCompetition.BinaryForms.synth_form
#print axioms StructureCompetition.BinaryForms.synth_trace
#print axioms StructureCompetition.BinaryForms.synth_energy
#print axioms StructureCompetition.BinaryForms.sampleBall_compact
#print axioms StructureCompetition.BinaryForms.sampleBall_nonempty
#print axioms StructureCompetition.BinaryForms.global_exists

-- ExtraRoot.lean
#print axioms StructureCompetition.BinaryForms.opposite_product
#print axioms StructureCompetition.BinaryForms.zero_between
#print axioms StructureCompetition.BinaryForms.gap_zero_mass
#print axioms StructureCompetition.BinaryForms.forced_closing

-- Flat.lean
#print axioms StructureCompetition.BinaryForms.flat_sign
#print axioms StructureCompetition.BinaryForms.flat_inward

-- Frequency.lean
#print axioms StructureCompetition.BinaryForms.oscillator_solution
#print axioms StructureCompetition.BinaryForms.LocalMaximum.frequency
#print axioms StructureCompetition.BinaryForms.angle_separation

-- Gaps.lean
#print axioms StructureCompetition.BinaryForms.gap_mem
#print axioms StructureCompetition.BinaryForms.Gap.outside
#print axioms StructureCompetition.BinaryForms.Gap.unique
#print axioms StructureCompetition.BinaryForms.Gap.separate
#print axioms StructureCompetition.BinaryForms.next_gap
#print axioms StructureCompetition.BinaryForms.gap_card
#print axioms StructureCompetition.BinaryForms.gap_picks

-- Grid.lean
#print axioms StructureCompetition.BinaryForms.step_positive
#print axioms StructureCompetition.BinaryForms.turns
#print axioms StructureCompetition.BinaryForms.sample_monotone
#print axioms StructureCompetition.BinaryForms.sample_mem
#print axioms StructureCompetition.BinaryForms.mesh_mem
#print axioms StructureCompetition.BinaryForms.mesh_card
#print axioms StructureCompetition.BinaryForms.sampleSum_form
#print axioms StructureCompetition.BinaryForms.sampleSum_trace
#print axioms StructureCompetition.BinaryForms.sample_step
#print axioms StructureCompetition.BinaryForms.sample_moment
#print axioms StructureCompetition.BinaryForms.sample_identity

-- Harmonic.lean
#print axioms StructureCompetition.BinaryForms.cis_add
#print axioms StructureCompetition.BinaryForms.cis_mul
#print axioms StructureCompetition.BinaryForms.cis_real
#print axioms StructureCompetition.BinaryForms.cis_half
#print axioms StructureCompetition.BinaryForms.cis_cartesian
#print axioms StructureCompetition.BinaryForms.wave_form
#print axioms StructureCompetition.BinaryForms.wave_coeff
#print axioms StructureCompetition.BinaryForms.wave_value
#print axioms StructureCompetition.BinaryForms.wave_trace
#print axioms StructureCompetition.BinaryForms.wave_feasible
#print axioms StructureCompetition.BinaryForms.wave_spectral

-- HarmonicNorm.lean
#print axioms StructureCompetition.BinaryForms.alternating_choose
#print axioms StructureCompetition.BinaryForms.wave_pair
#print axioms StructureCompetition.BinaryForms.wave_energy
#print axioms StructureCompetition.BinaryForms.wave_ratio
#print axioms StructureCompetition.BinaryForms.wave_contacts
#print axioms StructureCompetition.BinaryForms.radial_gap
#print axioms StructureCompetition.BinaryForms.radial_exception

-- Interpolate.lean
#print axioms StructureCompetition.BinaryForms.perpendicular_form
#print axioms StructureCompetition.BinaryForms.perpendicular_value
#print axioms StructureCompetition.BinaryForms.arc_nonzero
#print axioms StructureCompetition.BinaryForms.vanish_form
#print axioms StructureCompetition.BinaryForms.vanish_value
#print axioms StructureCompetition.BinaryForms.vanish_zero
#print axioms StructureCompetition.BinaryForms.vanish_nonzero
#print axioms StructureCompetition.BinaryForms.trace_sum
#print axioms StructureCompetition.BinaryForms.interpolate

-- Lift.lean
#print axioms StructureCompetition.BinaryForms.period_chart
#print axioms StructureCompetition.BinaryForms.chart_step
#print axioms StructureCompetition.BinaryForms.trace_chart
#print axioms StructureCompetition.BinaryForms.contact_power_shift
#print axioms StructureCompetition.BinaryForms.Lift.form
#print axioms StructureCompetition.BinaryForms.Support.lift
#print axioms StructureCompetition.BinaryForms.Lift.support
#print axioms StructureCompetition.BinaryForms.Lift.shift

-- Local.lean
#print axioms StructureCompetition.BinaryForms.StrictMaximum.localMax
#print axioms StructureCompetition.BinaryForms.GlobalMaximum.localMax
#print axioms StructureCompetition.BinaryForms.LocalMinimum.scale
#print axioms StructureCompetition.BinaryForms.normalized_spectral
#print axioms StructureCompetition.BinaryForms.LocalMinimum.maximum
#print axioms StructureCompetition.BinaryForms.energy_triangle
#print axioms StructureCompetition.BinaryForms.normalize_distance

-- MeanSign.lean
#print axioms StructureCompetition.BinaryForms.sign_ratio
#print axioms StructureCompetition.BinaryForms.short_segment
#print axioms StructureCompetition.BinaryForms.segment_sign
#print axioms StructureCompetition.BinaryForms.slope_sign

-- Moment.lean
#print axioms StructureCompetition.BinaryForms.radial_coeff_zero
#print axioms StructureCompetition.BinaryForms.radial_coeff_two
#print axioms StructureCompetition.BinaryForms.moment_cos
#print axioms StructureCompetition.BinaryForms.moment_two
#print axioms StructureCompetition.BinaryForms.half_choose
#print axioms StructureCompetition.BinaryForms.moment_rec
#print axioms StructureCompetition.BinaryForms.moment_exact

-- Multiplicity.lean
#print axioms StructureCompetition.BinaryForms.Vanishes.weaken
#print axioms StructureCompetition.BinaryForms.Vanishes.zero
#print axioms StructureCompetition.BinaryForms.Vanishes.derivative
#print axioms StructureCompetition.BinaryForms.Vanishes.add
#print axioms StructureCompetition.BinaryForms.Vanishes.mul_left
#print axioms StructureCompetition.BinaryForms.Vanishes.mul_zero

-- Neighbors.lean
#print axioms StructureCompetition.BinaryForms.chart_top
#print axioms StructureCompetition.BinaryForms.rest_card
#print axioms StructureCompetition.BinaryForms.rest_elem
#print axioms StructureCompetition.BinaryForms.prev_max
#print axioms StructureCompetition.BinaryForms.next_min
#print axioms StructureCompetition.BinaryForms.wrap_min

-- Normalize.lean
#print axioms StructureCompetition.BinaryForms.LocalMaximum.minimum
#print axioms StructureCompetition.BinaryForms.normalized_equivalence
#print axioms StructureCompetition.BinaryForms.normalize_iff
#print axioms StructureCompetition.BinaryForms.cone_bound
#print axioms StructureCompetition.BinaryForms.projection_nearest

-- Omitted.lean
#print axioms StructureCompetition.BinaryForms.erase_endpoint
#print axioms StructureCompetition.BinaryForms.active_sweep
#print axioms StructureCompetition.BinaryForms.eq_of_signed
#print axioms StructureCompetition.BinaryForms.Lift.endpoint

-- OneSided.lean
#print axioms StructureCompetition.BinaryForms.Active.square
#print axioms StructureCompetition.BinaryForms.Active.ne
#print axioms StructureCompetition.BinaryForms.Active.sign
#print axioms StructureCompetition.BinaryForms.inward_feasible
#print axioms StructureCompetition.BinaryForms.LocalMaximum.inward
#print axioms StructureCompetition.BinaryForms.LocalMaximum.weak

-- Oscillator.lean
#print axioms StructureCompetition.BinaryForms.LocalMaximum.constraint
#print axioms StructureCompetition.BinaryForms.oscillator_poly
#print axioms StructureCompetition.BinaryForms.LocalMaximum.oscillator

-- Parity.lean
#print axioms StructureCompetition.BinaryForms.sineProduct_left
#print axioms StructureCompetition.BinaryForms.sign_endpoints
#print axioms StructureCompetition.BinaryForms.variations_eq
#print axioms StructureCompetition.BinaryForms.variation_parity

-- Patterns.lean
#print axioms StructureCompetition.BinaryForms.Lift.pattern
#print axioms StructureCompetition.BinaryForms.constant_adjacent
#print axioms StructureCompetition.BinaryForms.Pattern.same
#print axioms StructureCompetition.BinaryForms.Pattern.even
#print axioms StructureCompetition.BinaryForms.Pattern.alternating_count
#print axioms StructureCompetition.BinaryForms.Pattern.parity

-- Powers.lean
#print axioms StructureCompetition.BinaryForms.lin_form
#print axioms StructureCompetition.BinaryForms.atom_form
#print axioms StructureCompetition.BinaryForms.atom_coeff
#print axioms StructureCompetition.BinaryForms.pair_atom
#print axioms StructureCompetition.BinaryForms.hom_atom
#print axioms StructureCompetition.BinaryForms.hom_lin
#print axioms StructureCompetition.BinaryForms.energy_atom
#print axioms StructureCompetition.BinaryForms.hom_add
#print axioms StructureCompetition.BinaryForms.hom_sub
#print axioms StructureCompetition.BinaryForms.hom_smul
#print axioms StructureCompetition.BinaryForms.hom_continuous
#print axioms StructureCompetition.BinaryForms.atom_distance
#print axioms StructureCompetition.BinaryForms.hom_bound

-- ProductGap.lean
#print axioms StructureCompetition.BinaryForms.cross_sum
#print axioms StructureCompetition.BinaryForms.slot_strict
#print axioms StructureCompetition.BinaryForms.slot_weak
#print axioms StructureCompetition.BinaryForms.product_gap

-- Projective.lean
#print axioms StructureCompetition.BinaryForms.vertical_value
#print axioms StructureCompetition.BinaryForms.antipodal
#print axioms StructureCompetition.BinaryForms.affine_or_vertical
#print axioms StructureCompetition.BinaryForms.direction_count
#print axioms StructureCompetition.BinaryForms.contacts_critical
#print axioms StructureCompetition.BinaryForms.contact_count

-- Quadrature.lean
#print axioms StructureCompetition.BinaryForms.pair_sum
#print axioms StructureCompetition.BinaryForms.radial_pair
#print axioms StructureCompetition.BinaryForms.moment_energy
#print axioms StructureCompetition.BinaryForms.moment_positive
#print axioms StructureCompetition.BinaryForms.radial_energy
#print axioms StructureCompetition.BinaryForms.radial_ratio
#print axioms StructureCompetition.BinaryForms.pair_square_le

-- Quotient.lean
#print axioms StructureCompetition.BinaryForms.rotation_quotient
#print axioms StructureCompetition.BinaryForms.LocalMaximum.double_variation

-- Radial.lean
#print axioms StructureCompetition.BinaryForms.radial_form
#print axioms StructureCompetition.BinaryForms.radial_trace
#print axioms StructureCompetition.BinaryForms.radial_spectral
#print axioms StructureCompetition.BinaryForms.radial_ne
#print axioms StructureCompetition.BinaryForms.overdetermined
#print axioms StructureCompetition.BinaryForms.constant_even
#print axioms StructureCompetition.BinaryForms.odd_nonconstant

-- RadialMax.lean
#print axioms StructureCompetition.BinaryForms.LocalMaximum.unit
#print axioms StructureCompetition.BinaryForms.energy_swap
#print axioms StructureCompetition.BinaryForms.energy_neg
#print axioms StructureCompetition.BinaryForms.spectral_neg
#print axioms StructureCompetition.BinaryForms.StrictMaximum.neg
#print axioms StructureCompetition.BinaryForms.radial_strict
#print axioms StructureCompetition.BinaryForms.radial_local_minimum
#print axioms StructureCompetition.BinaryForms.constant_maximum

-- RealRoots.lean
#print axioms StructureCompetition.BinaryForms.complex_pair
#print axioms StructureCompetition.BinaryForms.complex_pair_degree
#print axioms StructureCompetition.BinaryForms.LocalMaximum.all_real
#print axioms StructureCompetition.BinaryForms.LocalMaximum.real_split

-- Recognition.lean
#print axioms StructureCompetition.BinaryForms.wave_of_frequency
#print axioms StructureCompetition.BinaryForms.LocalMaximum.is_wave
#print axioms StructureCompetition.BinaryForms.GlobalMaximum.is_wave

-- Remaining.lean
#print axioms StructureCompetition.BinaryForms.RootMass.stage
#print axioms StructureCompetition.BinaryForms.RootMass.remaining
#print axioms StructureCompetition.BinaryForms.LocalMaximum.real_mass

-- Represent.lean
#print axioms StructureCompetition.BinaryForms.eq_of_pair
#print axioms StructureCompetition.BinaryForms.signed_cardinals
#print axioms StructureCompetition.BinaryForms.LocalMaximum.representation
#print axioms StructureCompetition.BinaryForms.support_of_nonneg
#print axioms StructureCompetition.BinaryForms.LocalMaximum.balance_finite

-- Rolle.lean
#print axioms StructureCompetition.BinaryForms.root_union
#print axioms StructureCompetition.BinaryForms.residual_sum
#print axioms StructureCompetition.BinaryForms.Marks.gap_roots
#print axioms StructureCompetition.BinaryForms.RootMass.sweep

-- RootLaw.lean
#print axioms StructureCompetition.BinaryForms.LocalMaximum.contact_lower
#print axioms StructureCompetition.BinaryForms.LocalMaximum.saturated
#print axioms StructureCompetition.BinaryForms.LocalMaximum.non_degenerate
#print axioms StructureCompetition.BinaryForms.binary_forms
#print axioms StructureCompetition.BinaryForms.binary_ratio

-- RootMass.lean
#print axioms StructureCompetition.BinaryForms.chart_mem
#print axioms StructureCompetition.BinaryForms.chart_shift
#print axioms StructureCompetition.BinaryForms.chart_self
#print axioms StructureCompetition.BinaryForms.chart_chart
#print axioms StructureCompetition.BinaryForms.chart_inj
#print axioms StructureCompetition.BinaryForms.trace_shift
#print axioms StructureCompetition.BinaryForms.order_shift
#print axioms StructureCompetition.BinaryForms.RootMass.of_orders
#print axioms StructureCompetition.BinaryForms.RootMass.at_chart

-- Rotor.lean
#print axioms StructureCompetition.BinaryForms.edge_coeff
#print axioms StructureCompetition.BinaryForms.edge_zero
#print axioms StructureCompetition.BinaryForms.Form.rotor
#print axioms StructureCompetition.BinaryForms.edge_adjoint
#print axioms StructureCompetition.BinaryForms.skew_identity
#print axioms StructureCompetition.BinaryForms.rotation_energy

-- Saturation.lean
#print axioms StructureCompetition.BinaryForms.Support.remaining_sign
#print axioms StructureCompetition.BinaryForms.Support.full
#print axioms StructureCompetition.BinaryForms.Support.all_contacts
#print axioms StructureCompetition.BinaryForms.LocalMaximum.contact_count_eq
#print axioms StructureCompetition.BinaryForms.LocalMaximum.all_active

-- Segment.lean
#print axioms StructureCompetition.BinaryForms.LocalMaximum.no_ray
#print axioms StructureCompetition.BinaryForms.LocalMaximum.no_segment
#print axioms StructureCompetition.BinaryForms.abs_eventually_small
#print axioms StructureCompetition.BinaryForms.axis_not_maximal

-- SignChoices.lean
#print axioms StructureCompetition.BinaryForms.Support.alternatives
#print axioms StructureCompetition.BinaryForms.Support.alternating

-- SignLaw.lean
#print axioms StructureCompetition.BinaryForms.cyclic_cuts
#print axioms StructureCompetition.BinaryForms.sign_variation
#print axioms StructureCompetition.BinaryForms.sign_variation_of_order

-- SmallSupport.lean
#print axioms StructureCompetition.BinaryForms.axis_spectral
#print axioms StructureCompetition.BinaryForms.axis_support
#print axioms StructureCompetition.BinaryForms.axes_support
#print axioms StructureCompetition.BinaryForms.Support.single_all
#print axioms StructureCompetition.BinaryForms.Support.double_all
#print axioms StructureCompetition.BinaryForms.Support.small_all

-- Spectral.lean
#print axioms StructureCompetition.BinaryForms.trace_add
#print axioms StructureCompetition.BinaryForms.trace_sub
#print axioms StructureCompetition.BinaryForms.trace_scale
#print axioms StructureCompetition.BinaryForms.trace_mul
#print axioms StructureCompetition.BinaryForms.trace_affine
#print axioms StructureCompetition.BinaryForms.trace_ext
#print axioms StructureCompetition.BinaryForms.spectral_pos
#print axioms StructureCompetition.BinaryForms.ratio_pos
#print axioms StructureCompetition.BinaryForms.spectral_scale
#print axioms StructureCompetition.BinaryForms.bombieri_scale
#print axioms StructureCompetition.BinaryForms.ratio_scale
#print axioms StructureCompetition.BinaryForms.ratio_sq
#print axioms StructureCompetition.BinaryForms.spectral_distance
#print axioms StructureCompetition.BinaryForms.spectral_unit_ne

-- Square.lean
#print axioms StructureCompetition.BinaryForms.rotor_lin
#print axioms StructureCompetition.BinaryForms.LocalMaximum.exclude_square
#print axioms StructureCompetition.BinaryForms.LocalMaximum.vertical_simple
#print axioms StructureCompetition.BinaryForms.LocalMaximum.no_repeated_affine

-- Stationary.lean
#print axioms StructureCompetition.BinaryForms.mixture_derivative
#print axioms StructureCompetition.BinaryForms.Support.stationary
#print axioms StructureCompetition.BinaryForms.Support.single
#print axioms StructureCompetition.BinaryForms.Support.perpendicular
#print axioms StructureCompetition.BinaryForms.cosine_rev
#print axioms StructureCompetition.BinaryForms.Support.pair_first
#print axioms StructureCompetition.BinaryForms.Support.double

-- Support.lean
#print axioms StructureCompetition.BinaryForms.axis_form
#print axioms StructureCompetition.BinaryForms.axis_pair
#print axioms StructureCompetition.BinaryForms.axis_value
#print axioms StructureCompetition.BinaryForms.mixture_form
#print axioms StructureCompetition.BinaryForms.mixture_pair
#print axioms StructureCompetition.BinaryForms.mixture_value
#print axioms StructureCompetition.BinaryForms.Support.form
#print axioms StructureCompetition.BinaryForms.Support.nonzero
#print axioms StructureCompetition.BinaryForms.Support.nonempty
#print axioms StructureCompetition.BinaryForms.Support.location
#print axioms StructureCompetition.BinaryForms.Support.sign
#print axioms StructureCompetition.BinaryForms.Support.pairing
#print axioms StructureCompetition.BinaryForms.Support.mass
#print axioms StructureCompetition.BinaryForms.Support.size

-- Sweep.lean
#print axioms StructureCompetition.BinaryForms.sweep_apply
#print axioms StructureCompetition.BinaryForms.Vanishes.sweep
#print axioms StructureCompetition.BinaryForms.Vanishes.pole
#print axioms StructureCompetition.BinaryForms.sweep_quotient
#print axioms StructureCompetition.BinaryForms.sweep_between

-- Taylor.lean
#print axioms StructureCompetition.BinaryForms.shifted_trace_deriv
#print axioms StructureCompetition.BinaryForms.trace_taylor

-- Trial.lean
#print axioms StructureCompetition.BinaryForms.trial_energy
#print axioms StructureCompetition.BinaryForms.scaled_trial_continuous
#print axioms StructureCompetition.BinaryForms.LocalMaximum.scaled
#print axioms StructureCompetition.BinaryForms.small_first_bound

-- TwoAxes.lean
#print axioms StructureCompetition.BinaryForms.axes_pythagoras
#print axioms StructureCompetition.BinaryForms.axes_abs
#print axioms StructureCompetition.BinaryForms.circle_power_le
#print axioms StructureCompetition.BinaryForms.circle_power_lt
#print axioms StructureCompetition.BinaryForms.distinct_cos_lt
#print axioms StructureCompetition.BinaryForms.axes_form
#print axioms StructureCompetition.BinaryForms.axes_trace
#print axioms StructureCompetition.BinaryForms.axes_bound
#print axioms StructureCompetition.BinaryForms.axes_feasible
#print axioms StructureCompetition.BinaryForms.axes_slack
#print axioms StructureCompetition.BinaryForms.axes_values

-- Variation.lean
#print axioms StructureCompetition.BinaryForms.positive_limit_nonpos
#print axioms StructureCompetition.BinaryForms.vanishing_error
#print axioms StructureCompetition.BinaryForms.LocalMaximum.first_nonpos
#print axioms StructureCompetition.BinaryForms.LocalMaximum.first
#print axioms StructureCompetition.BinaryForms.LocalMaximum.second
#print axioms StructureCompetition.BinaryForms.LocalMaximum.rotating
