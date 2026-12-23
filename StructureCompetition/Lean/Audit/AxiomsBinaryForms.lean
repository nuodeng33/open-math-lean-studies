module

public import StructureCompetition.BinaryForms

-- Every public lemma and theorem in this chapter.

-- AbsolutePowers.lean
#print axioms StructureCompetition.BinaryForms.halfline_derivative
#print axioms StructureCompetition.BinaryForms.abs_power_first
#print axioms StructureCompetition.BinaryForms.abs_power_second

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

-- Admissible.lean
#print axioms StructureCompetition.BinaryForms.Admissible.grid_pos
#print axioms StructureCompetition.BinaryForms.Admissible.degree
#print axioms StructureCompetition.BinaryForms.Admissible.abs
#print axioms StructureCompetition.BinaryForms.Admissible.power
#print axioms StructureCompetition.BinaryForms.Support.admissible
#print axioms StructureCompetition.BinaryForms.mem_modes
#print axioms StructureCompetition.BinaryForms.mode_zero
#print axioms StructureCompetition.BinaryForms.mode_double
#print axioms StructureCompetition.BinaryForms.mode_basic
#print axioms StructureCompetition.BinaryForms.Admissible.nonempty

-- Aggregate.lean
#print axioms StructureCompetition.BinaryForms.cap_pos
#print axioms StructureCompetition.BinaryForms.CriticalFrame.double_product
#print axioms StructureCompetition.BinaryForms.CriticalFrame.aggregate

-- Alternation.lean
#print axioms StructureCompetition.BinaryForms.sin_pos_chart
#print axioms StructureCompetition.BinaryForms.kernel_deriv_ne
#print axioms StructureCompetition.BinaryForms.kernel_flip
#print axioms StructureCompetition.BinaryForms.uniform_sign

-- Anchors.lean
#print axioms StructureCompetition.BinaryForms.Gap.unique_right
#print axioms StructureCompetition.BinaryForms.charge_sites
#print axioms StructureCompetition.BinaryForms.anchor_roots

-- Angular.lean
#print axioms StructureCompetition.BinaryForms.trace_smooth
#print axioms StructureCompetition.BinaryForms.rotor_eval
#print axioms StructureCompetition.BinaryForms.affine_derivative
#print axioms StructureCompetition.BinaryForms.cos_nonzero_dense
#print axioms StructureCompetition.BinaryForms.trace_derivative
#print axioms StructureCompetition.BinaryForms.contact_stationary
#print axioms StructureCompetition.BinaryForms.rotor_ne_zero

-- AngularRatio.lean
#print axioms StructureCompetition.BinaryForms.cis_ratio
#print axioms StructureCompetition.BinaryForms.continuous_cis
#print axioms StructureCompetition.BinaryForms.continuous_angular
#print axioms StructureCompetition.BinaryForms.FullArc.matching
#print axioms StructureCompetition.BinaryForms.ArcMatch.equation
#print axioms StructureCompetition.BinaryForms.ArcMatch.regular
#print axioms StructureCompetition.BinaryForms.ArcMatch.local_solves

-- Annihilation.lean
#print axioms StructureCompetition.BinaryForms.mesh_pos
#print axioms StructureCompetition.BinaryForms.displacement
#print axioms StructureCompetition.BinaryForms.small_projection
#print axioms StructureCompetition.BinaryForms.CriticalFrame.test_contact
#print axioms StructureCompetition.BinaryForms.CriticalFrame.test_output

-- Annihilator.lean
#print axioms StructureCompetition.BinaryForms.kernel_value
#print axioms StructureCompetition.BinaryForms.kernel_insert
#print axioms StructureCompetition.BinaryForms.kernel_derivative
#print axioms StructureCompetition.BinaryForms.kernel_at
#print axioms StructureCompetition.BinaryForms.stage_form
#print axioms StructureCompetition.BinaryForms.stage_start
#print axioms StructureCompetition.BinaryForms.stage_step
#print axioms StructureCompetition.BinaryForms.stage_finish

-- ArcChain.lean
#print axioms StructureCompetition.BinaryForms.ArcChain.changes_eq
#print axioms StructureCompetition.BinaryForms.common_critical
#print axioms StructureCompetition.BinaryForms.common_contact
#print axioms StructureCompetition.BinaryForms.ArcChain.expected_sign

-- ArcComplete.lean
#print axioms StructureCompetition.BinaryForms.ArcChain.varies
#print axioms StructureCompetition.BinaryForms.ArcChain.complete
#print axioms StructureCompetition.BinaryForms.ArcChain.counts

-- ArcCount.lean
#print axioms StructureCompetition.BinaryForms.critical_exhaustion
#print axioms StructureCompetition.BinaryForms.opposite_at_gap
#print axioms StructureCompetition.BinaryForms.chain_of_contacts
#print axioms StructureCompetition.BinaryForms.ArcChain.last_opposite

-- ArcInterlace.lean
#print axioms StructureCompetition.BinaryForms.CriticalFrame.left_card
#print axioms StructureCompetition.BinaryForms.CriticalFrame.left_product
#print axioms StructureCompetition.BinaryForms.CriticalFrame.left_subset
#print axioms StructureCompetition.BinaryForms.CriticalFrame.arc_interlace

-- ArcLift.lean
#print axioms StructureCompetition.BinaryForms.chain_at
#print axioms StructureCompetition.BinaryForms.single_inactive

-- ArcPacking.lean
#print axioms StructureCompetition.BinaryForms.arc_mem
#print axioms StructureCompetition.BinaryForms.CriticalFrame.bounds
#print axioms StructureCompetition.BinaryForms.CriticalFrame.arc
#print axioms StructureCompetition.BinaryForms.CriticalFrame.gap_count
#print axioms StructureCompetition.BinaryForms.CriticalFrame.missing

-- ArcParameter.lean
#print axioms StructureCompetition.BinaryForms.FullArc.oriented
#print axioms StructureCompetition.BinaryForms.FullArc.deriv_negative
#print axioms StructureCompetition.BinaryForms.FullArc.param_deriv
#print axioms StructureCompetition.BinaryForms.FullArc.matching_cosine

-- ArcProduct.lean
#print axioms StructureCompetition.BinaryForms.length_sum
#print axioms StructureCompetition.BinaryForms.CriticalFrame.length_bound
#print axioms StructureCompetition.BinaryForms.finite_amgm
#print axioms StructureCompetition.BinaryForms.CriticalFrame.large_product

-- ArcRigidity.lean
#print axioms StructureCompetition.BinaryForms.ArcChain.overrun
#print axioms StructureCompetition.BinaryForms.ArcChain.earlier

-- ArcUnique.lean
#print axioms StructureCompetition.BinaryForms.ArcChain.rigid

-- Arrays.lean
#print axioms StructureCompetition.BinaryForms.word_count
#print axioms StructureCompetition.BinaryForms.word_bound
#print axioms StructureCompetition.BinaryForms.word_weight
#print axioms StructureCompetition.BinaryForms.tensor_symmetric
#print axioms StructureCompetition.BinaryForms.Symmetric.depends_card
#print axioms StructureCompetition.BinaryForms.toForm_degree
#print axioms StructureCompetition.BinaryForms.toForm_coeff
#print axioms StructureCompetition.BinaryForms.Symmetric.entry
#print axioms StructureCompetition.BinaryForms.Symmetric.represented
#print axioms StructureCompetition.BinaryForms.Form.recovered
#print axioms StructureCompetition.BinaryForms.tensor_bijective

-- Asymptotic.lean
#print axioms StructureCompetition.BinaryForms.fourier_wave_global
#print axioms StructureCompetition.BinaryForms.effective_local
#print axioms StructureCompetition.BinaryForms.effective_ratio
#print axioms StructureCompetition.BinaryForms.asymptotic_ratio

-- AxesExclude.lean
#print axioms StructureCompetition.BinaryForms.axis_ne
#print axioms StructureCompetition.BinaryForms.cross_form
#print axioms StructureCompetition.BinaryForms.cross_ne
#print axioms StructureCompetition.BinaryForms.cross_trace
#print axioms StructureCompetition.BinaryForms.cross_feasible
#print axioms StructureCompetition.BinaryForms.two_not_maximal

-- AxisLabels.lean
#print axioms StructureCompetition.BinaryForms.axis_right_angle
#print axioms StructureCompetition.BinaryForms.signed_cos
#print axioms StructureCompetition.BinaryForms.signed_sin
#print axioms StructureCompetition.BinaryForms.signed_even
#print axioms StructureCompetition.BinaryForms.signed_odd
#print axioms StructureCompetition.BinaryForms.relative_axis
#print axioms StructureCompetition.BinaryForms.axes_action
#print axioms StructureCompetition.BinaryForms.axes_rep

-- AxisRates.lean
#print axioms StructureCompetition.BinaryForms.SingleAxis.gain
#print axioms StructureCompetition.BinaryForms.DoubleAxis.gain
#print axioms StructureCompetition.BinaryForms.DoubleAxis.cubic_gain

-- Balance.lean
#print axioms StructureCompetition.BinaryForms.trace_neg
#print axioms StructureCompetition.BinaryForms.Support.neg
#print axioms StructureCompetition.BinaryForms.radial_support
#print axioms StructureCompetition.BinaryForms.LocalMaximum.balanced
#print axioms StructureCompetition.BinaryForms.LocalMinimum.balanced
#print axioms StructureCompetition.BinaryForms.Support.read_weight
#print axioms StructureCompetition.BinaryForms.Support.unique

-- BalanceLaw.lean
#print axioms StructureCompetition.BinaryForms.Support.point
#print axioms StructureCompetition.BinaryForms.Support.complete
#print axioms StructureCompetition.BinaryForms.Support.constant
#print axioms StructureCompetition.BinaryForms.balance_iff

-- Basis.lean
#print axioms StructureCompetition.BinaryForms.cardinal_forms
#print axioms StructureCompetition.BinaryForms.finite_bound

-- Bernstein.lean
#print axioms StructureCompetition.BinaryForms.double_match
#print axioms StructureCompetition.BinaryForms.wave_no_match
#print axioms StructureCompetition.BinaryForms.bernstein

-- BernsteinGrid.lean
#print axioms StructureCompetition.BinaryForms.node_gap
#print axioms StructureCompetition.BinaryForms.wave_changes
#print axioms StructureCompetition.BinaryForms.large_grid

-- BernsteinPhase.lean
#print axioms StructureCompetition.BinaryForms.large_phase
#print axioms StructureCompetition.BinaryForms.wave_derivative
#print axioms StructureCompetition.BinaryForms.scaled_derivative

-- BinomialPeak.lean
#print axioms StructureCompetition.BinaryForms.mass_sum
#print axioms StructureCompetition.BinaryForms.mass_nonnegative
#print axioms StructureCompetition.BinaryForms.mass_step
#print axioms StructureCompetition.BinaryForms.mass_compare
#print axioms StructureCompetition.BinaryForms.mass_maximum
#print axioms StructureCompetition.BinaryForms.mass_peak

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

-- BoundaryBranch.lean
#print axioms StructureCompetition.BinaryForms.DiskData.finite_fiber
#print axioms StructureCompetition.BinaryForms.RatioBranch.cluster_root
#print axioms StructureCompetition.BinaryForms.RatioBranch.limit
#print axioms StructureCompetition.BinaryForms.disk_closure
#print axioms StructureCompetition.BinaryForms.RatioBranch.extension

-- BoundarySlope.lean
#print axioms StructureCompetition.BinaryForms.ClosedRatio.agrees_local
#print axioms StructureCompetition.BinaryForms.LiftedArc.slope

-- Cancellation.lean
#print axioms StructureCompetition.BinaryForms.additional_double
#print axioms StructureCompetition.BinaryForms.cancelled_power

-- CenteredArcs.lean
#print axioms StructureCompetition.BinaryForms.center_bounds
#print axioms StructureCompetition.BinaryForms.centered_sine
#print axioms StructureCompetition.BinaryForms.CriticalFrame.shifted_set
#print axioms StructureCompetition.BinaryForms.CriticalFrame.center_count

-- Changes.lean
#print axioms StructureCompetition.BinaryForms.gap_last
#print axioms StructureCompetition.BinaryForms.change_mem
#print axioms StructureCompetition.BinaryForms.change_card
#print axioms StructureCompetition.BinaryForms.change_last

-- ChebChain.lean
#print axioms StructureCompetition.BinaryForms.cheb_site_value
#print axioms StructureCompetition.BinaryForms.cheb_card
#print axioms StructureCompetition.BinaryForms.cheb_last
#print axioms StructureCompetition.BinaryForms.cheb_chain

-- ChebDefect.lean
#print axioms StructureCompetition.BinaryForms.extra_positive
#print axioms StructureCompetition.BinaryForms.cheb_quadratic_form
#print axioms StructureCompetition.BinaryForms.cheb_quadratic_value
#print axioms StructureCompetition.BinaryForms.cheb_quadratic_positive
#print axioms StructureCompetition.BinaryForms.cheb_defect

-- ChebDerivative.lean
#print axioms StructureCompetition.BinaryForms.transverse_value
#print axioms StructureCompetition.BinaryForms.cheb_derivative
#print axioms StructureCompetition.BinaryForms.cheb_factor

-- ChebIdentity.lean
#print axioms StructureCompetition.BinaryForms.cheb_identity
#print axioms StructureCompetition.BinaryForms.cheb_bernstein
#print axioms StructureCompetition.BinaryForms.inactive_identity

-- ChebRigid.lean
#print axioms StructureCompetition.BinaryForms.step_lt_pi
#print axioms StructureCompetition.BinaryForms.choose_cheb_parameter
#print axioms StructureCompetition.BinaryForms.ArcChain.cheb_eq
#print axioms StructureCompetition.BinaryForms.ArcChain.inactive

-- ChebSites.lean
#print axioms StructureCompetition.BinaryForms.cos_step_pos
#print axioms StructureCompetition.BinaryForms.internal_angle
#print axioms StructureCompetition.BinaryForms.internal_cos
#print axioms StructureCompetition.BinaryForms.cheb_position
#print axioms StructureCompetition.BinaryForms.cheb_order

-- Chebyshev.lean
#print axioms StructureCompetition.BinaryForms.cheb_form
#print axioms StructureCompetition.BinaryForms.cheb_cos
#print axioms StructureCompetition.BinaryForms.cheb_trace
#print axioms StructureCompetition.BinaryForms.cheb_feasible
#print axioms StructureCompetition.BinaryForms.cheb_stationary

-- ChooseScale.lean
#print axioms StructureCompetition.BinaryForms.choose_geometric
#print axioms StructureCompetition.BinaryForms.choose_rises
#print axioms StructureCompetition.BinaryForms.log_forty_eight
#print axioms StructureCompetition.BinaryForms.million_log
#print axioms StructureCompetition.BinaryForms.Balanced.loss_large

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

-- ClassLabels.lean
#print axioms StructureCompetition.BinaryForms.CriticalPoint.rep
#print axioms StructureCompetition.BinaryForms.label_realized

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

-- ClosedRatio.lean
#print axioms StructureCompetition.BinaryForms.DiskData.closed_branch
#print axioms StructureCompetition.BinaryForms.mem_closed_disk
#print axioms StructureCompetition.BinaryForms.ClosedRatio.graph
#print axioms StructureCompetition.BinaryForms.ClosedRatio.boundary_root
#print axioms StructureCompetition.BinaryForms.ClosedRatio.turn
#print axioms StructureCompetition.BinaryForms.ClosedRatio.odd_closed

-- Closest.lean
#print axioms StructureCompetition.BinaryForms.projection_bijection
#print axioms StructureCompetition.BinaryForms.wave_varies
#print axioms StructureCompetition.BinaryForms.harmonic_closest
#print axioms StructureCompetition.BinaryForms.radial_closest
#print axioms StructureCompetition.BinaryForms.error_minimum
#print axioms StructureCompetition.BinaryForms.error_unit
#print axioms StructureCompetition.BinaryForms.Nearest.unit_error

-- Codes.lean
#print axioms StructureCompetition.BinaryForms.labels_mem
#print axioms StructureCompetition.BinaryForms.labels_card

-- CodimensionOne.lean
#print axioms StructureCompetition.BinaryForms.balanced_one_inactive
#print axioms StructureCompetition.BinaryForms.no_single_inactive
#print axioms StructureCompetition.BinaryForms.cheb_not_maximal

-- CommonSite.lean
#print axioms StructureCompetition.BinaryForms.difference_size
#print axioms StructureCompetition.BinaryForms.Lift.rigid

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

-- CompactGraph.lean
#print axioms StructureCompetition.BinaryForms.ratio_bound
#print axioms StructureCompetition.BinaryForms.ratio_compact

-- Compare.lean
#print axioms StructureCompetition.BinaryForms.small_intermediate
#print axioms StructureCompetition.BinaryForms.RotationAt.bound
#print axioms StructureCompetition.BinaryForms.Compares.bound

-- Concentrated.lean
#print axioms StructureCompetition.BinaryForms.CriticalFrame.concentrated
#print axioms StructureCompetition.BinaryForms.Dominant.concentration
#print axioms StructureCompetition.BinaryForms.LightEnergy.energy

-- Congruence.lean
#print axioms StructureCompetition.BinaryForms.cis_one_iff
#print axioms StructureCompetition.BinaryForms.cis_eq_iff
#print axioms StructureCompetition.BinaryForms.mem_modes_residue
#print axioms StructureCompetition.BinaryForms.critical_residue

-- Constraint.lean
#print axioms StructureCompetition.BinaryForms.double_plus_one
#print axioms StructureCompetition.BinaryForms.constraint_form
#print axioms StructureCompetition.BinaryForms.trace_square
#print axioms StructureCompetition.BinaryForms.constraint_value
#print axioms StructureCompetition.BinaryForms.constraint_derivative
#print axioms StructureCompetition.BinaryForms.constraint_order

-- ContactCone.lean
#print axioms StructureCompetition.BinaryForms.FirstOrder.zero
#print axioms StructureCompetition.BinaryForms.FirstOrder.finite
#print axioms StructureCompetition.BinaryForms.FirstOrder.balanced
#print axioms StructureCompetition.BinaryForms.critical_iff
#print axioms StructureCompetition.BinaryForms.first_iff
#print axioms StructureCompetition.BinaryForms.supporting_iff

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

-- CosineProduct.lean
#print axioms StructureCompetition.BinaryForms.sine_lower
#print axioms StructureCompetition.BinaryForms.short_sines
#print axioms StructureCompetition.BinaryForms.half_factorization
#print axioms StructureCompetition.BinaryForms.cosine_cap

-- CosineThreshold.lean
#print axioms StructureCompetition.BinaryForms.log_cos_positive
#print axioms StructureCompetition.BinaryForms.degree_angle
#print axioms StructureCompetition.BinaryForms.degree_cos_pos
#print axioms StructureCompetition.BinaryForms.log_cos_increasing
#print axioms StructureCompetition.BinaryForms.six_cosine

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

-- CriticalChord.lean
#print axioms StructureCompetition.BinaryForms.CriticalFrame.mode_degree
#print axioms StructureCompetition.BinaryForms.CriticalFrame.mode_chord
#print axioms StructureCompetition.BinaryForms.CriticalFrame.endpoint

-- CriticalExpense.lean
#print axioms StructureCompetition.BinaryForms.log_cos_quadratic
#print axioms StructureCompetition.BinaryForms.CriticalFrame.product_energy
#print axioms StructureCompetition.BinaryForms.outside_product
#print axioms StructureCompetition.BinaryForms.CriticalFrame.expense

-- CriticalFrame.lean
#print axioms StructureCompetition.BinaryForms.make_frame
#print axioms StructureCompetition.BinaryForms.CriticalFrame.location
#print axioms StructureCompetition.BinaryForms.CriticalFrame.end_mem
#print axioms StructureCompetition.BinaryForms.CriticalFrame.base_notMem
#print axioms StructureCompetition.BinaryForms.CriticalFrame.active_count

-- CriticalModes.lean
#print axioms StructureCompetition.BinaryForms.criticalModes_value
#print axioms StructureCompetition.BinaryForms.criticalModes_coeff
#print axioms StructureCompetition.BinaryForms.degree_power_factor
#print axioms StructureCompetition.BinaryForms.criticalModes_square
#print axioms StructureCompetition.BinaryForms.FourierData.criticalModes_center

-- CriticalProduct.lean
#print axioms StructureCompetition.BinaryForms.CriticalFrame.multiplier
#print axioms StructureCompetition.BinaryForms.CriticalFrame.top_positive
#print axioms StructureCompetition.BinaryForms.CriticalFrame.product

-- Criticality.lean
#print axioms StructureCompetition.BinaryForms.CriticalPoint.first
#print axioms StructureCompetition.BinaryForms.FirstOrder.supporting
#print axioms StructureCompetition.BinaryForms.Supporting.first
#print axioms StructureCompetition.BinaryForms.Support.critical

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

-- CubicEstimate.lean
#print axioms StructureCompetition.BinaryForms.cubic_tail
#print axioms StructureCompetition.BinaryForms.cubic_denominator
#print axioms StructureCompetition.BinaryForms.cubic_probe

-- CubicExclude.lean
#print axioms StructureCompetition.BinaryForms.cubic_improvement
#print axioms StructureCompetition.BinaryForms.cubic_not_maximal
#print axioms StructureCompetition.BinaryForms.Support.large

-- CubicLimit.lean
#print axioms StructureCompetition.BinaryForms.diagonal_energy_limit
#print axioms StructureCompetition.BinaryForms.diagonal_upper
#print axioms StructureCompetition.BinaryForms.diagonal_limit

-- CubicPath.lean
#print axioms StructureCompetition.BinaryForms.cubic_start
#print axioms StructureCompetition.BinaryForms.cubic_form
#print axioms StructureCompetition.BinaryForms.cubic_safe
#print axioms StructureCompetition.BinaryForms.cubic_feasible
#print axioms StructureCompetition.BinaryForms.cubic_energy
#print axioms StructureCompetition.BinaryForms.cubic_distance

-- CubicTests.lean
#print axioms StructureCompetition.BinaryForms.hom_spectral_sq
#print axioms StructureCompetition.BinaryForms.cubic_coeff_energy
#print axioms StructureCompetition.BinaryForms.cubic_near
#print axioms StructureCompetition.BinaryForms.cubic_first_test
#print axioms StructureCompetition.BinaryForms.cubic_second_test

-- CurvatureBudget.lean
#print axioms StructureCompetition.BinaryForms.chord_cost
#print axioms StructureCompetition.BinaryForms.Dominant.curvature
#print axioms StructureCompetition.BinaryForms.Dominant.curvature_explicit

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

-- DerivativePeak.lean
#print axioms StructureCompetition.BinaryForms.CriticalFrame.large_derivative
#print axioms StructureCompetition.BinaryForms.CriticalFrame.amplitude_lower
#print axioms StructureCompetition.BinaryForms.CriticalFrame.rates

-- Descent.lean
#print axioms StructureCompetition.BinaryForms.noncritical_gain
#print axioms StructureCompetition.BinaryForms.feasible_chord
#print axioms StructureCompetition.BinaryForms.competitor_gain

-- Determinant.lean
#print axioms StructureCompetition.BinaryForms.expand_quadratic
#print axioms StructureCompetition.BinaryForms.determinant_identity
#print axioms StructureCompetition.BinaryForms.independent_gap
#print axioms StructureCompetition.BinaryForms.nonreal_gap

-- DiagonalClass.lean
#print axioms StructureCompetition.BinaryForms.chart_preserves_orthogonal
#print axioms StructureCompetition.BinaryForms.chart_axes
#print axioms StructureCompetition.BinaryForms.unit_diagonal
#print axioms StructureCompetition.BinaryForms.cubic_exception_iff

-- DiagonalOrbit.lean
#print axioms StructureCompetition.BinaryForms.Motion.ratio_eq
#print axioms StructureCompetition.BinaryForms.Motion.limit
#print axioms StructureCompetition.BinaryForms.diagonal_axes
#print axioms StructureCompetition.BinaryForms.diagonal_pair
#print axioms StructureCompetition.BinaryForms.DoubleAxis.normal
#print axioms StructureCompetition.BinaryForms.DoubleAxis.model

-- Difference.lean
#print axioms StructureCompetition.BinaryForms.Lift.amplitude_eq
#print axioms StructureCompetition.BinaryForms.difference_repr
#print axioms StructureCompetition.BinaryForms.signed_margin
#print axioms StructureCompetition.BinaryForms.Lift.margin
#print axioms StructureCompetition.BinaryForms.difference_sign
#print axioms StructureCompetition.BinaryForms.difference_double

-- DifferenceMVT.lean
#print axioms StructureCompetition.BinaryForms.centered_derivative
#print axioms StructureCompetition.BinaryForms.paired_derivative
#print axioms StructureCompetition.BinaryForms.centered_mvt
#print axioms StructureCompetition.BinaryForms.double_mvt

-- Directional.lean
#print axioms StructureCompetition.BinaryForms.Form.as_mixture
#print axioms StructureCompetition.BinaryForms.sweep_mixture
#print axioms StructureCompetition.BinaryForms.sweep_representable
#print axioms StructureCompetition.BinaryForms.RootMass.root
#print axioms StructureCompetition.BinaryForms.RootMass.degree

-- DiskCluster.lean
#print axioms StructureCompetition.BinaryForms.disk_cluster_subsingleton
#print axioms StructureCompetition.BinaryForms.disk_cluster_limit

-- DiskDerivative.lean
#print axioms StructureCompetition.BinaryForms.diskCritical_eval
#print axioms StructureCompetition.BinaryForms.diskCritical_degree
#print axioms StructureCompetition.BinaryForms.deriv_cis
#print axioms StructureCompetition.BinaryForms.deriv_mode_cis
#print axioms StructureCompetition.BinaryForms.FourierData.disk_critical_angle
#print axioms StructureCompetition.BinaryForms.FourierData.disk_critical_zero

-- DiskEquation.lean
#print axioms StructureCompetition.BinaryForms.ratio_center
#print axioms StructureCompetition.BinaryForms.DiskData.ratio_ne
#print axioms StructureCompetition.BinaryForms.ratio_iff
#print axioms StructureCompetition.BinaryForms.DiskData.inside
#print axioms StructureCompetition.BinaryForms.ratio_continuous
#print axioms StructureCompetition.BinaryForms.ratio_closed

-- DiskPolynomial.lean
#print axioms StructureCompetition.BinaryForms.disk_degree
#print axioms StructureCompetition.BinaryForms.disk_value
#print axioms StructureCompetition.BinaryForms.disk_even
#print axioms StructureCompetition.BinaryForms.FourierData.disk_center
#print axioms StructureCompetition.BinaryForms.FourierData.disk_angle

-- DiskSymmetry.lean
#print axioms StructureCompetition.BinaryForms.norm_root_unity
#print axioms StructureCompetition.BinaryForms.disk_turn
#print axioms StructureCompetition.BinaryForms.RatioBranch.turned
#print axioms StructureCompetition.BinaryForms.RatioBranch.exhaust
#print axioms StructureCompetition.BinaryForms.RatioBranch.distinct
#print axioms StructureCompetition.BinaryForms.RatioBranch.odd_inverse
#print axioms StructureCompetition.BinaryForms.RatioBranch.equation

-- Double.lean
#print axioms StructureCompetition.BinaryForms.double_zero_rotation
#print axioms StructureCompetition.BinaryForms.LocalMaximum.no_double_zero
#print axioms StructureCompetition.BinaryForms.padded_square

-- DoubledFrame.lean
#print axioms StructureCompetition.BinaryForms.inject_cis
#print axioms StructureCompetition.BinaryForms.CriticalFrame.doubled
#print axioms StructureCompetition.BinaryForms.CriticalFrame.disk_regular

-- Duality.lean
#print axioms StructureCompetition.BinaryForms.nuclear_iff_balance
#print axioms StructureCompetition.BinaryForms.dual_equality
#print axioms StructureCompetition.BinaryForms.critical_cases
#print axioms StructureCompetition.BinaryForms.dual_cases

-- EdgeGrid.lean
#print axioms StructureCompetition.BinaryForms.tick_inside
#print axioms StructureCompetition.BinaryForms.tick_identical
#print axioms StructureCompetition.BinaryForms.CriticalFrame.grid

-- EdgeSamples.lean
#print axioms StructureCompetition.BinaryForms.LiftedArc.sample_rate
#print axioms StructureCompetition.BinaryForms.LiftedArc.rate_sum

-- Effective.lean
#print axioms StructureCompetition.BinaryForms.CriticalFrame.effective
#print axioms StructureCompetition.BinaryForms.Balanced.effective
#print axioms StructureCompetition.BinaryForms.LocalMaximum.effective
#print axioms StructureCompetition.BinaryForms.LocalMaximum.effective_nonconstant

-- EnergyGain.lean
#print axioms StructureCompetition.BinaryForms.ratio_upper
#print axioms StructureCompetition.BinaryForms.squared_decrease
#print axioms StructureCompetition.BinaryForms.EnergyGain.improves

-- EntropyGap.lean
#print axioms StructureCompetition.BinaryForms.entropy_zero
#print axioms StructureCompetition.BinaryForms.slope_zero
#print axioms StructureCompetition.BinaryForms.entropy_deriv
#print axioms StructureCompetition.BinaryForms.entropy_second
#print axioms StructureCompetition.BinaryForms.slope_bound

-- EntropyWindow.lean
#print axioms StructureCompetition.BinaryForms.entropy_expand
#print axioms StructureCompetition.BinaryForms.mass_entropy
#print axioms StructureCompetition.BinaryForms.entropy_window
#print axioms StructureCompetition.BinaryForms.log_entropy_window

-- EqualGaps.lean
#print axioms StructureCompetition.BinaryForms.Lift.reflect_erase
#print axioms StructureCompetition.BinaryForms.Lift.neighbor_sum
#print axioms StructureCompetition.BinaryForms.Lift.adjacent_width
#print axioms StructureCompetition.BinaryForms.Lift.closing_width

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

-- ExponentialLoss.lean
#print axioms StructureCompetition.BinaryForms.CriticalFrame.head_sum
#print axioms StructureCompetition.BinaryForms.CriticalFrame.exponential_loss
#print axioms StructureCompetition.BinaryForms.CriticalFrame.positive_rate

-- ExteriorBound.lean
#print axioms StructureCompetition.BinaryForms.tangent_to_exterior
#print axioms StructureCompetition.BinaryForms.CriticalFrame.exterior_upper
#print axioms StructureCompetition.BinaryForms.CriticalFrame.exterior_bound

-- ExtraDirection.lean
#print axioms StructureCompetition.BinaryForms.CriticalFrame.farthest
#print axioms StructureCompetition.BinaryForms.CriticalFrame.extra_cos
#print axioms StructureCompetition.BinaryForms.CriticalFrame.extra_product

-- ExtraRoot.lean
#print axioms StructureCompetition.BinaryForms.opposite_product
#print axioms StructureCompetition.BinaryForms.zero_between
#print axioms StructureCompetition.BinaryForms.gap_zero_mass
#print axioms StructureCompetition.BinaryForms.forced_closing

-- FiniteRestriction.lean
#print axioms StructureCompetition.BinaryForms.aggregate_lower
#print axioms StructureCompetition.BinaryForms.CriticalFrame.lower
#print axioms StructureCompetition.BinaryForms.CriticalFrame.finite_restriction

-- FixedEnergy.lean
#print axioms StructureCompetition.BinaryForms.same_radius_distance
#print axioms StructureCompetition.BinaryForms.fixed_energy_iff

-- Flat.lean
#print axioms StructureCompetition.BinaryForms.flat_sign
#print axioms StructureCompetition.BinaryForms.flat_inward

-- FourierData.lean
#print axioms StructureCompetition.BinaryForms.imaginary_power
#print axioms StructureCompetition.BinaryForms.imaginary_mixture
#print axioms StructureCompetition.BinaryForms.mixture_amplitude
#print axioms StructureCompetition.BinaryForms.fourier_data

-- Frequencies.lean
#print axioms StructureCompetition.BinaryForms.cis_zero
#print axioms StructureCompetition.BinaryForms.cis_pi
#print axioms StructureCompetition.BinaryForms.cis_neg
#print axioms StructureCompetition.BinaryForms.cis_ne
#print axioms StructureCompetition.BinaryForms.cis_sub
#print axioms StructureCompetition.BinaryForms.cis_sym
#print axioms StructureCompetition.BinaryForms.mode_value
#print axioms StructureCompetition.BinaryForms.mode_pi
#print axioms StructureCompetition.BinaryForms.cosine_power

-- Frequency.lean
#print axioms StructureCompetition.BinaryForms.oscillator_solution
#print axioms StructureCompetition.BinaryForms.LocalMaximum.frequency
#print axioms StructureCompetition.BinaryForms.angle_separation

-- FrequencyPhase.lean
#print axioms StructureCompetition.BinaryForms.phase_formula
#print axioms StructureCompetition.BinaryForms.relative_scale
#print axioms StructureCompetition.BinaryForms.phase_at_frequency
#print axioms StructureCompetition.BinaryForms.phase_derivative

-- Frobenius.lean
#print axioms StructureCompetition.BinaryForms.tensor_sub
#print axioms StructureCompetition.BinaryForms.tensor_scale
#print axioms StructureCompetition.BinaryForms.tensor_pair
#print axioms StructureCompetition.BinaryForms.tensor_frob
#print axioms StructureCompetition.BinaryForms.tensor_distance
#print axioms StructureCompetition.BinaryForms.tensor_atom
#print axioms StructureCompetition.BinaryForms.tensor_eval
#print axioms StructureCompetition.BinaryForms.RankOne.tensor
#print axioms StructureCompetition.BinaryForms.RankOne.form
#print axioms StructureCompetition.BinaryForms.Pure.preimage
#print axioms StructureCompetition.BinaryForms.tensor_pure

-- FullArc.lean
#print axioms StructureCompetition.BinaryForms.FullArc.values
#print axioms StructureCompetition.BinaryForms.FullArc.inactive
#print axioms StructureCompetition.BinaryForms.FullArc.sample
#print axioms StructureCompetition.BinaryForms.FullArc.length

-- FullContacts.lean
#print axioms StructureCompetition.BinaryForms.cheb_top
#print axioms StructureCompetition.BinaryForms.ArcChain.full
#print axioms StructureCompetition.BinaryForms.saturated_harmonic
#print axioms StructureCompetition.BinaryForms.one_inactive_normal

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

-- GridCharts.lean
#print axioms StructureCompetition.BinaryForms.short_sine
#print axioms StructureCompetition.BinaryForms.short_chord
#print axioms StructureCompetition.BinaryForms.local_chord

-- GridLabels.lean
#print axioms StructureCompetition.BinaryForms.radial_rep
#print axioms StructureCompetition.BinaryForms.axis_rep
#print axioms StructureCompetition.BinaryForms.regular_translation
#print axioms StructureCompetition.BinaryForms.regular_positive
#print axioms StructureCompetition.BinaryForms.regular_changes
#print axioms StructureCompetition.BinaryForms.regular_rep

-- GridOrbit.lean
#print axioms StructureCompetition.BinaryForms.Exhausts.shift
#print axioms StructureCompetition.BinaryForms.Exhausts.standard
#print axioms StructureCompetition.BinaryForms.Exhausts.nonconstant
#print axioms StructureCompetition.BinaryForms.regular_nonconstant
#print axioms StructureCompetition.BinaryForms.regular_balanced
#print axioms StructureCompetition.BinaryForms.regular_contact_set
#print axioms StructureCompetition.BinaryForms.regular_contact_count
#print axioms StructureCompetition.BinaryForms.regular_energy
#print axioms StructureCompetition.BinaryForms.regular_ratio

-- GridProduct.lean
#print axioms StructureCompetition.BinaryForms.grid_monic
#print axioms StructureCompetition.BinaryForms.grid_eval
#print axioms StructureCompetition.BinaryForms.grid_point_bounds

-- GridSamples.lean
#print axioms StructureCompetition.BinaryForms.CriticalFrame.sample_total
#print axioms StructureCompetition.BinaryForms.CriticalFrame.grid_samples

-- GridSpacing.lean
#print axioms StructureCompetition.BinaryForms.recut_match
#print axioms StructureCompetition.BinaryForms.PackedIntervals.separated
#print axioms StructureCompetition.BinaryForms.PackedIntervals.recut_set
#print axioms StructureCompetition.BinaryForms.PackedIntervals.center_count

-- GridWeights.lean
#print axioms StructureCompetition.BinaryForms.Support.signed
#print axioms StructureCompetition.BinaryForms.Support.reduction
#print axioms StructureCompetition.BinaryForms.Support.agree
#print axioms StructureCompetition.BinaryForms.Support.normal_form
#print axioms StructureCompetition.BinaryForms.signed_contacts
#print axioms StructureCompetition.BinaryForms.Support.grid_complete

-- GridWitness.lean
#print axioms StructureCompetition.BinaryForms.grid_sine
#print axioms StructureCompetition.BinaryForms.grid_translate
#print axioms StructureCompetition.BinaryForms.projection_witness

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

-- HarnackLower.lean
#print axioms StructureCompetition.BinaryForms.poisson_floor
#print axioms StructureCompetition.BinaryForms.harnack_inner
#print axioms StructureCompetition.BinaryForms.harnack_disk

-- HarnackModes.lean
#print axioms StructureCompetition.BinaryForms.CriticalFrame.mode_harnack
#print axioms StructureCompetition.BinaryForms.FourierData.circle_size
#print axioms StructureCompetition.BinaryForms.CriticalFrame.radial_amplitude
#print axioms StructureCompetition.BinaryForms.CriticalFrame.quarter_bound

-- HighFrequency.lean
#print axioms StructureCompetition.BinaryForms.relative_mode_eq
#print axioms StructureCompetition.BinaryForms.Dominant.fraction
#print axioms StructureCompetition.BinaryForms.Dominant.relative
#print axioms StructureCompetition.BinaryForms.Dominant.log_window
#print axioms StructureCompetition.BinaryForms.Dominant.entropy_window
#print axioms StructureCompetition.BinaryForms.Dominant.high_excluded

-- ImprovingRay.lean
#print axioms StructureCompetition.BinaryForms.gain_ray
#print axioms StructureCompetition.BinaryForms.gain_segment
#print axioms StructureCompetition.BinaryForms.gain_feasible
#print axioms StructureCompetition.BinaryForms.gain_both

-- InactiveForm.lean
#print axioms StructureCompetition.BinaryForms.cheb_endpoint
#print axioms StructureCompetition.BinaryForms.cheb_counts
#print axioms StructureCompetition.BinaryForms.one_inactive_iff

-- Integrated.lean
#print axioms StructureCompetition.BinaryForms.diff_norm
#print axioms StructureCompetition.BinaryForms.parseval_real
#print axioms StructureCompetition.BinaryForms.FourierData.integrated

-- InteriorExclusion.lean
#print axioms StructureCompetition.BinaryForms.curvature_small
#print axioms StructureCompetition.BinaryForms.curvature_large
#print axioms StructureCompetition.BinaryForms.Dominant.interior_excluded

-- InterlaceProduct.lean
#print axioms StructureCompetition.BinaryForms.Interlaced.product
#print axioms StructureCompetition.BinaryForms.first_injective
#print axioms StructureCompetition.BinaryForms.order_arcs

-- Interlacing.lean
#print axioms StructureCompetition.BinaryForms.Interlaced.rise
#print axioms StructureCompetition.BinaryForms.Interlaced.difference
#print axioms StructureCompetition.BinaryForms.difference_sin
#print axioms StructureCompetition.BinaryForms.difference_mean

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

-- KernelLimits.lean
#print axioms StructureCompetition.BinaryForms.SlopeSamples.interior_bound
#print axioms StructureCompetition.BinaryForms.slope_kernel
#print axioms StructureCompetition.BinaryForms.mesh_angle
#print axioms StructureCompetition.BinaryForms.slope_limit
#print axioms StructureCompetition.BinaryForms.SlopeSamples.boundary_bound

-- Labels.lean
#print axioms StructureCompetition.BinaryForms.Related.single
#print axioms StructureCompetition.BinaryForms.Related.single_iff
#print axioms StructureCompetition.BinaryForms.label_eq
#print axioms StructureCompetition.BinaryForms.label_invariant
#print axioms StructureCompetition.BinaryForms.signed_relation
#print axioms StructureCompetition.BinaryForms.Represents.signed

-- Landing.lean
#print axioms StructureCompetition.BinaryForms.finite_unity
#print axioms StructureCompetition.BinaryForms.ClosedRatio.land
#print axioms StructureCompetition.BinaryForms.ArcMatch.land

-- LargestShare.lean
#print axioms StructureCompetition.BinaryForms.dominant_exists
#print axioms StructureCompetition.BinaryForms.Dominant.half
#print axioms StructureCompetition.BinaryForms.Dominant.share_lower
#print axioms StructureCompetition.BinaryForms.Dominant.amplitude_lower
#print axioms StructureCompetition.BinaryForms.Dominant.weight_window

-- Lift.lean
#print axioms StructureCompetition.BinaryForms.period_chart
#print axioms StructureCompetition.BinaryForms.chart_step
#print axioms StructureCompetition.BinaryForms.trace_chart
#print axioms StructureCompetition.BinaryForms.contact_power_shift
#print axioms StructureCompetition.BinaryForms.Lift.form
#print axioms StructureCompetition.BinaryForms.Support.lift
#print axioms StructureCompetition.BinaryForms.Lift.support
#print axioms StructureCompetition.BinaryForms.Lift.shift

-- LiftedArc.lean
#print axioms StructureCompetition.BinaryForms.ArcMatch.branch
#print axioms StructureCompetition.BinaryForms.FullArc.lift
#print axioms StructureCompetition.BinaryForms.Parametrizes.monotone
#print axioms StructureCompetition.BinaryForms.Parametrizes.onto

-- Local.lean
#print axioms StructureCompetition.BinaryForms.StrictMaximum.localMax
#print axioms StructureCompetition.BinaryForms.GlobalMaximum.localMax
#print axioms StructureCompetition.BinaryForms.LocalMinimum.scale
#print axioms StructureCompetition.BinaryForms.normalized_spectral
#print axioms StructureCompetition.BinaryForms.LocalMinimum.maximum
#print axioms StructureCompetition.BinaryForms.energy_triangle
#print axioms StructureCompetition.BinaryForms.normalize_distance

-- LogBand.lean
#print axioms StructureCompetition.BinaryForms.Dominant.log_band_upper
#print axioms StructureCompetition.BinaryForms.Dominant.log_band_lower
#print axioms StructureCompetition.BinaryForms.Dominant.log_band_end

-- LogCap.lean
#print axioms StructureCompetition.BinaryForms.cap_exponential
#print axioms StructureCompetition.BinaryForms.log_cap
#print axioms StructureCompetition.BinaryForms.log_restriction

-- LogChord.lean
#print axioms StructureCompetition.BinaryForms.logarithmic_tangent
#print axioms StructureCompetition.BinaryForms.logChord.const
#print axioms StructureCompetition.BinaryForms.logChord.add
#print axioms StructureCompetition.BinaryForms.quadratic_chord

-- LogThresholds.lean
#print axioms StructureCompetition.BinaryForms.log_ten_small
#print axioms StructureCompetition.BinaryForms.log_successor_small
#print axioms StructureCompetition.BinaryForms.log_half_pi
#print axioms StructureCompetition.BinaryForms.log_concentration_margin
#print axioms StructureCompetition.BinaryForms.log_curvature_margin
#print axioms StructureCompetition.BinaryForms.small_entropy

-- LogarithmicLoss.lean
#print axioms StructureCompetition.BinaryForms.exterior_eventual
#print axioms StructureCompetition.BinaryForms.balanced_log_loss
#print axioms StructureCompetition.BinaryForms.local_log_loss

-- LossBound.lean
#print axioms StructureCompetition.BinaryForms.loss_arithmetic
#print axioms StructureCompetition.BinaryForms.log_le_twice_sqrt
#print axioms StructureCompetition.BinaryForms.CriticalFrame.loss_bound

-- LowExclusion.lean
#print axioms StructureCompetition.BinaryForms.CriticalFrame.heavy
#print axioms StructureCompetition.BinaryForms.Dominant.low_excluded

-- LowFrequency.lean
#print axioms StructureCompetition.BinaryForms.entropy_gap_bound
#print axioms StructureCompetition.BinaryForms.entropy_small
#print axioms StructureCompetition.BinaryForms.Dominant.log_energy
#print axioms StructureCompetition.BinaryForms.Dominant.low_energy

-- LowestMode.lean
#print axioms StructureCompetition.BinaryForms.padded_form
#print axioms StructureCompetition.BinaryForms.padded_trace
#print axioms StructureCompetition.BinaryForms.even_grid_gain
#print axioms StructureCompetition.BinaryForms.Admissible.alternating
#print axioms StructureCompetition.BinaryForms.mixed_grid_gain

-- MeanCover.lean
#print axioms StructureCompetition.BinaryForms.finite_mean_cover
#print axioms StructureCompetition.BinaryForms.paired_cover

-- MeanDifferences.lean
#print axioms StructureCompetition.BinaryForms.HasAngularMean.difference
#print axioms StructureCompetition.BinaryForms.HasAngularMean.iterated
#print axioms StructureCompetition.BinaryForms.paired_mean

-- MeanProjection.lean
#print axioms StructureCompetition.BinaryForms.meanWeight_bounds
#print axioms StructureCompetition.BinaryForms.proj_continuous
#print axioms StructureCompetition.BinaryForms.proj_polar
#print axioms StructureCompetition.BinaryForms.translated_weight
#print axioms StructureCompetition.BinaryForms.projection_mean

-- MeanSign.lean
#print axioms StructureCompetition.BinaryForms.sign_ratio
#print axioms StructureCompetition.BinaryForms.short_segment
#print axioms StructureCompetition.BinaryForms.segment_sign
#print axioms StructureCompetition.BinaryForms.slope_sign

-- Metric.lean
#print axioms StructureCompetition.BinaryForms.bombieri_nonneg
#print axioms StructureCompetition.BinaryForms.pair_le_bombieri
#print axioms StructureCompetition.BinaryForms.bombieri_distance
#print axioms StructureCompetition.BinaryForms.bombieri_triangle
#print axioms StructureCompetition.BinaryForms.unit_nonzero
#print axioms StructureCompetition.BinaryForms.energy_unit
#print axioms StructureCompetition.BinaryForms.unit_distance

-- Mirror.lean
#print axioms StructureCompetition.BinaryForms.reflect_top
#print axioms StructureCompetition.BinaryForms.reflect_open
#print axioms StructureCompetition.BinaryForms.reflect_closed
#print axioms StructureCompetition.BinaryForms.reflect_twice
#print axioms StructureCompetition.BinaryForms.reflect_axis
#print axioms StructureCompetition.BinaryForms.Lift.mirror_value
#print axioms StructureCompetition.BinaryForms.Lift.mirror

-- MissingArcs.lean
#print axioms StructureCompetition.BinaryForms.CriticalFrame.arc_card
#print axioms StructureCompetition.BinaryForms.CriticalFrame.arc_lt
#print axioms StructureCompetition.BinaryForms.lower_log_cost
#print axioms StructureCompetition.BinaryForms.Balanced.missing_arcs

-- ModeAllowance.lean
#print axioms StructureCompetition.BinaryForms.FourierData.exact_coefficient
#print axioms StructureCompetition.BinaryForms.Support.raw_bound
#print axioms StructureCompetition.BinaryForms.FourierData.mode_bound
#print axioms StructureCompetition.BinaryForms.FourierData.mode_normalization
#print axioms StructureCompetition.BinaryForms.FourierData.allowance

-- ModeBound.lean
#print axioms StructureCompetition.BinaryForms.lower_choose
#print axioms StructureCompetition.BinaryForms.mass_lower
#print axioms StructureCompetition.BinaryForms.small_grid_energy

-- ModeCircle.lean
#print axioms StructureCompetition.BinaryForms.CriticalFrame.criticalModes_ne
#print axioms StructureCompetition.BinaryForms.mode_circle
#print axioms StructureCompetition.BinaryForms.radial_extract
#print axioms StructureCompetition.BinaryForms.FourierData.unit_circle

-- ModeEnergy.lean
#print axioms StructureCompetition.BinaryForms.mode_sample
#print axioms StructureCompetition.BinaryForms.weighted_mode
#print axioms StructureCompetition.BinaryForms.mixture_energy

-- ModeHead.lean
#print axioms StructureCompetition.BinaryForms.prefactor
#print axioms StructureCompetition.BinaryForms.half_saving
#print axioms StructureCompetition.BinaryForms.CriticalFrame.head_term
#print axioms StructureCompetition.BinaryForms.geometric_margin

-- ModeShare.lean
#print axioms StructureCompetition.BinaryForms.power_real
#print axioms StructureCompetition.BinaryForms.factor_one
#print axioms StructureCompetition.BinaryForms.power_nonnegative
#print axioms StructureCompetition.BinaryForms.FourierData.total_power
#print axioms StructureCompetition.BinaryForms.FourierData.power_bound
#print axioms StructureCompetition.BinaryForms.FourierData.amplitude_bound
#print axioms StructureCompetition.BinaryForms.FourierData.share_le
#print axioms StructureCompetition.BinaryForms.FourierData.raw_le
#print axioms StructureCompetition.BinaryForms.relative_positive

-- ModeTail.lean
#print axioms StructureCompetition.BinaryForms.index_range
#print axioms StructureCompetition.BinaryForms.tail_weight
#print axioms StructureCompetition.BinaryForms.FourierData.tail_bound

-- ModeVariation.lean
#print axioms StructureCompetition.BinaryForms.difference_frequency
#print axioms StructureCompetition.BinaryForms.sine_product
#print axioms StructureCompetition.BinaryForms.cosine_test
#print axioms StructureCompetition.BinaryForms.low_mode_gain

-- ModeWeights.lean
#print axioms StructureCompetition.BinaryForms.cost_large
#print axioms StructureCompetition.BinaryForms.second_binomial
#print axioms StructureCompetition.BinaryForms.choose_from_two
#print axioms StructureCompetition.BinaryForms.mode_weight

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

-- Nuclear.lean
#print axioms StructureCompetition.BinaryForms.nuclear_max
#print axioms StructureCompetition.BinaryForms.pair_le_nuclear
#print axioms StructureCompetition.BinaryForms.pair_abs_nuclear
#print axioms StructureCompetition.BinaryForms.nuclear_nonneg
#print axioms StructureCompetition.BinaryForms.nuclear_add
#print axioms StructureCompetition.BinaryForms.nuclear_scale
#print axioms StructureCompetition.BinaryForms.norm_duality
#print axioms StructureCompetition.BinaryForms.nuclear_zero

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

-- Orbit.lean
#print axioms StructureCompetition.BinaryForms.Related.refl
#print axioms StructureCompetition.BinaryForms.Related.symm
#print axioms StructureCompetition.BinaryForms.Related.trans
#print axioms StructureCompetition.BinaryForms.chart_motion
#print axioms StructureCompetition.BinaryForms.move_inverse
#print axioms StructureCompetition.BinaryForms.scale_unit
#print axioms StructureCompetition.BinaryForms.same_contact_count

-- OrbitCount.lean
#print axioms StructureCompetition.BinaryForms.orbit_label
#print axioms StructureCompetition.BinaryForms.orbit_bijection
#print axioms StructureCompetition.BinaryForms.critical_orbits

-- OrthogonalModes.lean
#print axioms StructureCompetition.BinaryForms.unique_char
#print axioms StructureCompetition.BinaryForms.mode_root
#print axioms StructureCompetition.BinaryForms.mixed_sample
#print axioms StructureCompetition.BinaryForms.mode_orthogonal

-- Oscillator.lean
#print axioms StructureCompetition.BinaryForms.LocalMaximum.constraint
#print axioms StructureCompetition.BinaryForms.oscillator_poly
#print axioms StructureCompetition.BinaryForms.LocalMaximum.oscillator

-- PairedPoisson.lean
#print axioms StructureCompetition.BinaryForms.kernel_positive
#print axioms StructureCompetition.BinaryForms.kernel_nonneg
#print axioms StructureCompetition.BinaryForms.kernel_mono
#print axioms StructureCompetition.BinaryForms.radius_inner
#print axioms StructureCompetition.BinaryForms.angle_kernel_identity

-- Parity.lean
#print axioms StructureCompetition.BinaryForms.sineProduct_left
#print axioms StructureCompetition.BinaryForms.sign_endpoints
#print axioms StructureCompetition.BinaryForms.variations_eq
#print axioms StructureCompetition.BinaryForms.variation_parity

-- Parseval.lean
#print axioms StructureCompetition.BinaryForms.trig_extract
#print axioms StructureCompetition.BinaryForms.trig_inner
#print axioms StructureCompetition.BinaryForms.trig_parseval
#print axioms StructureCompetition.BinaryForms.trig_differentiated
#print axioms StructureCompetition.BinaryForms.FourierData.derivative

-- Patterns.lean
#print axioms StructureCompetition.BinaryForms.Lift.pattern
#print axioms StructureCompetition.BinaryForms.constant_adjacent
#print axioms StructureCompetition.BinaryForms.Pattern.same
#print axioms StructureCompetition.BinaryForms.Pattern.even
#print axioms StructureCompetition.BinaryForms.Pattern.alternating_count
#print axioms StructureCompetition.BinaryForms.Pattern.parity

-- PhaseGap.lean
#print axioms StructureCompetition.BinaryForms.phase_gap
#print axioms StructureCompetition.BinaryForms.quarter_mode
#print axioms StructureCompetition.BinaryForms.tilt_positive

-- PlaneTests.lean
#print axioms StructureCompetition.BinaryForms.shift_length
#print axioms StructureCompetition.BinaryForms.shift_norm
#print axioms StructureCompetition.BinaryForms.paired_projection
#print axioms StructureCompetition.BinaryForms.paired_zero
#print axioms StructureCompetition.BinaryForms.shifted_projection
#print axioms StructureCompetition.BinaryForms.paired_kill
#print axioms StructureCompetition.BinaryForms.plane_mixture

-- PoissonAverage.lean
#print axioms StructureCompetition.BinaryForms.on_circle
#print axioms StructureCompetition.BinaryForms.SlopeSamples.poisson_order
#print axioms StructureCompetition.BinaryForms.SlopeSamples.poisson_average

-- PoissonReadings.lean
#print axioms StructureCompetition.BinaryForms.pair_reading_value
#print axioms StructureCompetition.BinaryForms.RatioBranch.poisson_integrable
#print axioms StructureCompetition.BinaryForms.RatioBranch.pair_integrable
#print axioms StructureCompetition.BinaryForms.RatioBranch.pair_mean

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

-- Projection.lean
#print axioms StructureCompetition.BinaryForms.RankOne.at_angle
#print axioms StructureCompetition.BinaryForms.Nearest.distance
#print axioms StructureCompetition.BinaryForms.nearest_iff
#print axioms StructureCompetition.BinaryForms.closest_image
#print axioms StructureCompetition.BinaryForms.projection_injective
#print axioms StructureCompetition.BinaryForms.closest_card
#print axioms StructureCompetition.BinaryForms.normalized_lines

-- ProjectionFactors.lean
#print axioms StructureCompetition.BinaryForms.projection_factors
#print axioms StructureCompetition.BinaryForms.factorial_mesh
#print axioms StructureCompetition.BinaryForms.residual_power
#print axioms StructureCompetition.BinaryForms.projection_log

-- ProjectionLower.lean
#print axioms StructureCompetition.BinaryForms.projection_lower

-- ProjectionMVT.lean
#print axioms StructureCompetition.BinaryForms.paired_power
#print axioms StructureCompetition.BinaryForms.projection_nonnegative

-- Projective.lean
#print axioms StructureCompetition.BinaryForms.vertical_value
#print axioms StructureCompetition.BinaryForms.antipodal
#print axioms StructureCompetition.BinaryForms.affine_or_vertical
#print axioms StructureCompetition.BinaryForms.direction_count
#print axioms StructureCompetition.BinaryForms.contacts_critical
#print axioms StructureCompetition.BinaryForms.contact_count

-- ProjectiveEdges.lean
#print axioms StructureCompetition.BinaryForms.doubled_angle
#print axioms StructureCompetition.BinaryForms.square_chart
#print axioms StructureCompetition.BinaryForms.same_chart
#print axioms StructureCompetition.BinaryForms.ClosedRatio.same_point
#print axioms StructureCompetition.BinaryForms.CriticalFrame.lifted_disjoint

-- QuadraticRates.lean
#print axioms StructureCompetition.BinaryForms.grid_rate
#print axioms StructureCompetition.BinaryForms.normalized_rate
#print axioms StructureCompetition.BinaryForms.quadratic_rate
#print axioms StructureCompetition.BinaryForms.cubic_rate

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

-- RadialLift.lean
#print axioms StructureCompetition.BinaryForms.radial_inside
#print axioms StructureCompetition.BinaryForms.radial_potential

-- RadialLower.lean
#print axioms StructureCompetition.BinaryForms.cover_margin
#print axioms StructureCompetition.BinaryForms.radial_lower

-- RadialMax.lean
#print axioms StructureCompetition.BinaryForms.LocalMaximum.unit
#print axioms StructureCompetition.BinaryForms.energy_swap
#print axioms StructureCompetition.BinaryForms.energy_neg
#print axioms StructureCompetition.BinaryForms.spectral_neg
#print axioms StructureCompetition.BinaryForms.StrictMaximum.neg
#print axioms StructureCompetition.BinaryForms.radial_strict
#print axioms StructureCompetition.BinaryForms.radial_local_minimum
#print axioms StructureCompetition.BinaryForms.constant_maximum

-- RadialSlope.lean
#print axioms StructureCompetition.BinaryForms.radius_one
#print axioms StructureCompetition.BinaryForms.radius_norm
#print axioms StructureCompetition.BinaryForms.radius_deriv
#print axioms StructureCompetition.BinaryForms.radius_limit
#print axioms StructureCompetition.BinaryForms.radial_transfer
#print axioms StructureCompetition.BinaryForms.radial_log
#print axioms StructureCompetition.BinaryForms.radial_log_match

-- RadialUpper.lean
#print axioms StructureCompetition.BinaryForms.LightEnergy.power_bound
#print axioms StructureCompetition.BinaryForms.CriticalFrame.radial_upper

-- RadiusChord.lean
#print axioms StructureCompetition.BinaryForms.tilt_radius
#print axioms StructureCompetition.BinaryForms.scaled_distance
#print axioms StructureCompetition.BinaryForms.tilt_away
#print axioms StructureCompetition.BinaryForms.root_log_twice
#print axioms StructureCompetition.BinaryForms.root_chord

-- RankedKernel.lean
#print axioms StructureCompetition.BinaryForms.PackedIntervals.farthest
#print axioms StructureCompetition.BinaryForms.PackedIntervals.mesh

-- Rates.lean
#print axioms StructureCompetition.BinaryForms.shrink_radius
#print axioms StructureCompetition.BinaryForms.Improves.scale
#print axioms StructureCompetition.BinaryForms.ImprovementLimit.scale

-- RatioBranches.lean
#print axioms StructureCompetition.BinaryForms.mem_disk
#print axioms StructureCompetition.BinaryForms.disk_open
#print axioms StructureCompetition.BinaryForms.disk_zero
#print axioms StructureCompetition.BinaryForms.DiskData.lift
#print axioms StructureCompetition.BinaryForms.DiskData.branch
#print axioms StructureCompetition.BinaryForms.RatioBranch.diff

-- RatioCover.lean
#print axioms StructureCompetition.BinaryForms.local_projection
#print axioms StructureCompetition.BinaryForms.DiskData.local_ratio
#print axioms StructureCompetition.BinaryForms.DiskData.proj_injective
#print axioms StructureCompetition.BinaryForms.DiskData.proj_open
#print axioms StructureCompetition.BinaryForms.DiskData.covering

-- RatioDerivative.lean
#print axioms StructureCompetition.BinaryForms.eval_product_smooth
#print axioms StructureCompetition.BinaryForms.ratio_smooth
#print axioms StructureCompetition.BinaryForms.ratio_partial
#print axioms StructureCompetition.BinaryForms.span_invertible

-- RatioImplicit.lean
#print axioms StructureCompetition.BinaryForms.local_ratio
#print axioms StructureCompetition.BinaryForms.LocalRatio.matches

-- RatioPotential.lean
#print axioms StructureCompetition.BinaryForms.RatioBranch.holomorphic
#print axioms StructureCompetition.BinaryForms.RatioBranch.nonnegative
#print axioms StructureCompetition.BinaryForms.RatioBranch.potential_zero
#print axioms StructureCompetition.BinaryForms.RatioBranch.potential_even
#print axioms StructureCompetition.BinaryForms.RatioBranch.harmonic
#print axioms StructureCompetition.BinaryForms.RatioBranch.average

-- RatioUniqueness.lean
#print axioms StructureCompetition.BinaryForms.disk_preconnected
#print axioms StructureCompetition.BinaryForms.DiskData.agreement
#print axioms StructureCompetition.BinaryForms.RatioBranch.unique
#print axioms StructureCompetition.BinaryForms.RatioBranch.center
#print axioms StructureCompetition.BinaryForms.RatioBranch.nonzero
#print axioms StructureCompetition.BinaryForms.RatioBranch.reflection
#print axioms StructureCompetition.BinaryForms.RatioBranch.even

-- RealModes.lean
#print axioms StructureCompetition.BinaryForms.sample_reflect
#print axioms StructureCompetition.BinaryForms.amplitude_sample
#print axioms StructureCompetition.BinaryForms.amplitude_modes
#print axioms StructureCompetition.BinaryForms.FourierData.cosines
#print axioms StructureCompetition.BinaryForms.amplitude_nonnegative
#print axioms StructureCompetition.BinaryForms.FourierData.top

-- RealRoots.lean
#print axioms StructureCompetition.BinaryForms.complex_pair
#print axioms StructureCompetition.BinaryForms.complex_pair_degree
#print axioms StructureCompetition.BinaryForms.LocalMaximum.all_real
#print axioms StructureCompetition.BinaryForms.LocalMaximum.real_split

-- RealWeights.lean
#print axioms StructureCompetition.BinaryForms.paired_weight
#print axioms StructureCompetition.BinaryForms.FourierData.reduced
#print axioms StructureCompetition.BinaryForms.FourierData.energy_formula
#print axioms StructureCompetition.BinaryForms.FourierData.integrated_real

-- Recognition.lean
#print axioms StructureCompetition.BinaryForms.wave_of_frequency
#print axioms StructureCompetition.BinaryForms.LocalMaximum.is_wave
#print axioms StructureCompetition.BinaryForms.GlobalMaximum.is_wave

-- ReflectedSum.lean
#print axioms StructureCompetition.BinaryForms.paired_sum
#print axioms StructureCompetition.BinaryForms.FourierData.constant_term

-- Regular.lean
#print axioms StructureCompetition.BinaryForms.regular_form
#print axioms StructureCompetition.BinaryForms.mode_positive
#print axioms StructureCompetition.BinaryForms.Admissible.mass_pos
#print axioms StructureCompetition.BinaryForms.Admissible.value_pos
#print axioms StructureCompetition.BinaryForms.regular_value
#print axioms StructureCompetition.BinaryForms.regular_feasible
#print axioms StructureCompetition.BinaryForms.mode_node
#print axioms StructureCompetition.BinaryForms.regular_node
#print axioms StructureCompetition.BinaryForms.regular_spectral
#print axioms StructureCompetition.BinaryForms.active_modes

-- RegularContacts.lean
#print axioms StructureCompetition.BinaryForms.regular_quantization
#print axioms StructureCompetition.BinaryForms.quantized_site
#print axioms StructureCompetition.BinaryForms.regular_contacts
#print axioms StructureCompetition.BinaryForms.regular_lift

-- RelativeEnergy.lean
#print axioms StructureCompetition.BinaryForms.Balanced.energy_one
#print axioms StructureCompetition.BinaryForms.half_tail_cost
#print axioms StructureCompetition.BinaryForms.relative_upper
#print axioms StructureCompetition.BinaryForms.Balanced.coarse_amplitude
#print axioms StructureCompetition.BinaryForms.Balanced.coarse_energy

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

-- RigidMotion.lean
#print axioms StructureCompetition.BinaryForms.inverse_angle
#print axioms StructureCompetition.BinaryForms.motion_mixture
#print axioms StructureCompetition.BinaryForms.Form.move
#print axioms StructureCompetition.BinaryForms.Motion.pairing
#print axioms StructureCompetition.BinaryForms.Motion.sub
#print axioms StructureCompetition.BinaryForms.Motion.bombieri_eq
#print axioms StructureCompetition.BinaryForms.Motion.spectral_eq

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

-- RootsChord.lean
#print axioms StructureCompetition.BinaryForms.radial_sum_eq
#print axioms StructureCompetition.BinaryForms.radial_sum_chord
#print axioms StructureCompetition.BinaryForms.tilted_roots
#print axioms StructureCompetition.BinaryForms.tilted_chord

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

-- SecondKind.lean
#print axioms StructureCompetition.BinaryForms.chebU_form
#print axioms StructureCompetition.BinaryForms.chebU_sin
#print axioms StructureCompetition.BinaryForms.inside_argument
#print axioms StructureCompetition.BinaryForms.chebU_trace

-- Segment.lean
#print axioms StructureCompetition.BinaryForms.LocalMaximum.no_ray
#print axioms StructureCompetition.BinaryForms.LocalMaximum.no_segment
#print axioms StructureCompetition.BinaryForms.abs_eventually_small
#print axioms StructureCompetition.BinaryForms.axis_not_maximal

-- SharpRates.lean
#print axioms StructureCompetition.BinaryForms.Improves.not_local
#print axioms StructureCompetition.BinaryForms.cubic_bound
#print axioms StructureCompetition.BinaryForms.ImprovementLimit.no_quadratic
#print axioms StructureCompetition.BinaryForms.quadratic_iff
#print axioms StructureCompetition.BinaryForms.exact_cubic

-- ShiftedArcs.lean
#print axioms StructureCompetition.BinaryForms.arcShift_step
#print axioms StructureCompetition.BinaryForms.CriticalFrame.shifted_order
#print axioms StructureCompetition.BinaryForms.CriticalFrame.shifted_next

-- Sieve.lean
#print axioms StructureCompetition.BinaryForms.sum_unity
#print axioms StructureCompetition.BinaryForms.Admissible.root
#print axioms StructureCompetition.BinaryForms.mode_shift
#print axioms StructureCompetition.BinaryForms.sieve
#print axioms StructureCompetition.BinaryForms.packet_form
#print axioms StructureCompetition.BinaryForms.packet_trace
#print axioms StructureCompetition.BinaryForms.packet_expansion

-- SignChoices.lean
#print axioms StructureCompetition.BinaryForms.Support.alternatives
#print axioms StructureCompetition.BinaryForms.Support.alternating

-- SignLaw.lean
#print axioms StructureCompetition.BinaryForms.cyclic_cuts
#print axioms StructureCompetition.BinaryForms.sign_variation
#print axioms StructureCompetition.BinaryForms.sign_variation_of_order

-- SignedModes.lean
#print axioms StructureCompetition.BinaryForms.conj_cis
#print axioms StructureCompetition.BinaryForms.signed_cosine
#print axioms StructureCompetition.BinaryForms.mixture_expansion
#print axioms StructureCompetition.BinaryForms.fourier_symmetry

-- SineJensen.lean
#print axioms StructureCompetition.BinaryForms.doubled_sine_mean
#print axioms StructureCompetition.BinaryForms.Interlaced.row

-- SineProduct.lean
#print axioms StructureCompetition.BinaryForms.positive_nodes
#print axioms StructureCompetition.BinaryForms.sine_grid
#print axioms StructureCompetition.BinaryForms.half_turn
#print axioms StructureCompetition.BinaryForms.sine_half

-- SineSplit.lean
#print axioms StructureCompetition.BinaryForms.sine_trace
#print axioms StructureCompetition.BinaryForms.sine_imaginary
#print axioms StructureCompetition.BinaryForms.sine_split
#print axioms StructureCompetition.BinaryForms.sine_progression

-- Sites.lean
#print axioms StructureCompetition.BinaryForms.node_zero
#print axioms StructureCompetition.BinaryForms.node_last
#print axioms StructureCompetition.BinaryForms.node_succ
#print axioms StructureCompetition.BinaryForms.node_strict
#print axioms StructureCompetition.BinaryForms.sites_card
#print axioms StructureCompetition.BinaryForms.node_mem
#print axioms StructureCompetition.BinaryForms.node_location
#print axioms StructureCompetition.BinaryForms.Support.nodes
#print axioms StructureCompetition.BinaryForms.Support.grid

-- Slit.lean
#print axioms StructureCompetition.BinaryForms.unit_cis
#print axioms StructureCompetition.BinaryForms.FourierData.laurent_trace
#print axioms StructureCompetition.BinaryForms.slit_trace
#print axioms StructureCompetition.BinaryForms.slit_equal
#print axioms StructureCompetition.BinaryForms.slit_exclusion
#print axioms StructureCompetition.BinaryForms.CriticalFrame.disk_data

-- SmallArc.lean
#print axioms StructureCompetition.BinaryForms.cheb_continuous
#print axioms StructureCompetition.BinaryForms.cheb_distance
#print axioms StructureCompetition.BinaryForms.small_no_max
#print axioms StructureCompetition.BinaryForms.codim_one_arc

-- SmallCheb.lean
#print axioms StructureCompetition.BinaryForms.cheb_rotation
#print axioms StructureCompetition.BinaryForms.cheb_three
#print axioms StructureCompetition.BinaryForms.cheb_four
#print axioms StructureCompetition.BinaryForms.cheb_five

-- SmallDerivatives.lean
#print axioms StructureCompetition.BinaryForms.normFour_deriv
#print axioms StructureCompetition.BinaryForms.normFive_deriv
#print axioms StructureCompetition.BinaryForms.quartic_bound
#print axioms StructureCompetition.BinaryForms.quintic_bound

-- SmallEnergy.lean
#print axioms StructureCompetition.BinaryForms.energy_three
#print axioms StructureCompetition.BinaryForms.energy_four
#print axioms StructureCompetition.BinaryForms.energy_five
#print axioms StructureCompetition.BinaryForms.normThree_deriv
#print axioms StructureCompetition.BinaryForms.normThree_strict

-- SmallMonotone.lean
#print axioms StructureCompetition.BinaryForms.quartic_start
#print axioms StructureCompetition.BinaryForms.quintic_start
#print axioms StructureCompetition.BinaryForms.normFour_strict
#print axioms StructureCompetition.BinaryForms.normFive_strict
#print axioms StructureCompetition.BinaryForms.small_increasing

-- SmallSupport.lean
#print axioms StructureCompetition.BinaryForms.axis_spectral
#print axioms StructureCompetition.BinaryForms.axis_support
#print axioms StructureCompetition.BinaryForms.axes_support
#print axioms StructureCompetition.BinaryForms.Support.single_all
#print axioms StructureCompetition.BinaryForms.Support.double_all
#print axioms StructureCompetition.BinaryForms.Support.small_all

-- SmallTangent.lean
#print axioms StructureCompetition.BinaryForms.small_tangent
#print axioms StructureCompetition.BinaryForms.angle_square
#print axioms StructureCompetition.BinaryForms.angle_small
#print axioms StructureCompetition.BinaryForms.angle_estimate

-- Spacing.lean
#print axioms StructureCompetition.BinaryForms.constant_gaps
#print axioms StructureCompetition.BinaryForms.gap_span
#print axioms StructureCompetition.BinaryForms.Lift.spacing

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

-- Sphere.lean
#print axioms StructureCompetition.BinaryForms.error_compare
#print axioms StructureCompetition.BinaryForms.worst_iff
#print axioms StructureCompetition.BinaryForms.local_targets
#print axioms StructureCompetition.BinaryForms.global_targets

-- SplitRotor.lean
#print axioms StructureCompetition.BinaryForms.exact_split
#print axioms StructureCompetition.BinaryForms.imaginary_perp
#print axioms StructureCompetition.BinaryForms.imaginary_vanishing
#print axioms StructureCompetition.BinaryForms.imaginary_rotor

-- Square.lean
#print axioms StructureCompetition.BinaryForms.rotor_lin
#print axioms StructureCompetition.BinaryForms.LocalMaximum.exclude_square
#print axioms StructureCompetition.BinaryForms.LocalMaximum.vertical_simple
#print axioms StructureCompetition.BinaryForms.LocalMaximum.no_repeated_affine

-- SquareRootLoss.lean
#print axioms StructureCompetition.BinaryForms.varies_of_critical
#print axioms StructureCompetition.BinaryForms.Balanced.loss_bound
#print axioms StructureCompetition.BinaryForms.liminf_real_lower
#print axioms StructureCompetition.BinaryForms.sqrt_loss_limit
#print axioms StructureCompetition.BinaryForms.balanced_sqrt_loss
#print axioms StructureCompetition.BinaryForms.local_sqrt_loss

-- Stationary.lean
#print axioms StructureCompetition.BinaryForms.mixture_derivative
#print axioms StructureCompetition.BinaryForms.Support.stationary
#print axioms StructureCompetition.BinaryForms.Support.single
#print axioms StructureCompetition.BinaryForms.Support.perpendicular
#print axioms StructureCompetition.BinaryForms.cosine_rev
#print axioms StructureCompetition.BinaryForms.Support.pair_first
#print axioms StructureCompetition.BinaryForms.Support.double

-- Strict.lean
#print axioms StructureCompetition.BinaryForms.StrictUpToScale.scale
#print axioms StructureCompetition.BinaryForms.StrictMaximum.strict
#print axioms StructureCompetition.BinaryForms.radial_strict_ratio
#print axioms StructureCompetition.BinaryForms.StrictUpToScale.worst

-- Subarcs.lean
#print axioms StructureCompetition.BinaryForms.edge_start
#print axioms StructureCompetition.BinaryForms.edge_end
#print axioms StructureCompetition.BinaryForms.edge_succ
#print axioms StructureCompetition.BinaryForms.edge_order
#print axioms StructureCompetition.BinaryForms.LiftedArc.cut
#print axioms StructureCompetition.BinaryForms.LiftedArc.cut_total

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

-- SymmetricDifference.lean
#print axioms StructureCompetition.BinaryForms.paired_sub
#print axioms StructureCompetition.BinaryForms.paired_scale
#print axioms StructureCompetition.BinaryForms.paired_finset
#print axioms StructureCompetition.BinaryForms.centered_le
#print axioms StructureCompetition.BinaryForms.paired_le

-- Symmetry.lean
#print axioms StructureCompetition.BinaryForms.chart_back
#print axioms StructureCompetition.BinaryForms.Lift.unique
#print axioms StructureCompetition.BinaryForms.Lift.mirror_eq
#print axioms StructureCompetition.BinaryForms.Lift.symmetric
#print axioms StructureCompetition.BinaryForms.Lift.reflects

-- TangentLimit.lean
#print axioms StructureCompetition.BinaryForms.CriticalFrame.tangent_sample
#print axioms StructureCompetition.BinaryForms.mesh_tangent_limit
#print axioms StructureCompetition.BinaryForms.CriticalFrame.tangent_total

-- TangentMesh.lean
#print axioms StructureCompetition.BinaryForms.RatioBranch.nonneg_center
#print axioms StructureCompetition.BinaryForms.cos_positive
#print axioms StructureCompetition.BinaryForms.tangent_segment
#print axioms StructureCompetition.BinaryForms.tangent_mesh

-- Taylor.lean
#print axioms StructureCompetition.BinaryForms.shifted_trace_deriv
#print axioms StructureCompetition.BinaryForms.trace_taylor

-- TensorCases.lean
#print axioms StructureCompetition.BinaryForms.NearestTensor.distance
#print axioms StructureCompetition.BinaryForms.WorstGlobal.nearest
#print axioms StructureCompetition.BinaryForms.WorstLocal.nonglobal

-- TensorNearest.lean
#print axioms StructureCompetition.BinaryForms.tensor_nearest
#print axioms StructureCompetition.BinaryForms.tensor_minimum
#print axioms StructureCompetition.BinaryForms.tensor_error
#print axioms StructureCompetition.BinaryForms.nearest_image
#print axioms StructureCompetition.BinaryForms.harmonic_tensors
#print axioms StructureCompetition.BinaryForms.radial_tensors

-- TensorSphere.lean
#print axioms StructureCompetition.BinaryForms.local_tensor_iff
#print axioms StructureCompetition.BinaryForms.global_tensor_iff
#print axioms StructureCompetition.BinaryForms.StrictlyWorst.tensor
#print axioms StructureCompetition.BinaryForms.Symmetric.classification

-- TestPlane.lean
#print axioms StructureCompetition.BinaryForms.coordAt_cis
#print axioms StructureCompetition.BinaryForms.coordAt_bound
#print axioms StructureCompetition.BinaryForms.coordAt_add
#print axioms StructureCompetition.BinaryForms.coordAt_sub
#print axioms StructureCompetition.BinaryForms.coordAt_scale
#print axioms StructureCompetition.BinaryForms.coordAt_formula
#print axioms StructureCompetition.BinaryForms.cis_im
#print axioms StructureCompetition.BinaryForms.plane_eval
#print axioms StructureCompetition.BinaryForms.polar_around

-- TiltBand.lean
#print axioms StructureCompetition.BinaryForms.Dominant.band_upper
#print axioms StructureCompetition.BinaryForms.extract_at_peak
#print axioms StructureCompetition.BinaryForms.Dominant.band_lower

-- TiltTerm.lean
#print axioms StructureCompetition.BinaryForms.FourierData.coeff_two
#print axioms StructureCompetition.BinaryForms.Dominant.tilt_all
#print axioms StructureCompetition.BinaryForms.diff_mode_bound
#print axioms StructureCompetition.BinaryForms.Dominant.tilt_term

-- TiltWeights.lean
#print axioms StructureCompetition.BinaryForms.tilt_step
#print axioms StructureCompetition.BinaryForms.tilt_monotone
#print axioms StructureCompetition.BinaryForms.Dominant.tilt_weight

-- TopAmplitude.lean
#print axioms StructureCompetition.BinaryForms.imaginary_axis
#print axioms StructureCompetition.BinaryForms.circle_norm
#print axioms StructureCompetition.BinaryForms.imaginary_cheb
#print axioms StructureCompetition.BinaryForms.cheb_amplitude

-- TopBound.lean
#print axioms StructureCompetition.BinaryForms.FourierData.extreme
#print axioms StructureCompetition.BinaryForms.weighted_cost
#print axioms StructureCompetition.BinaryForms.FourierData.top_bound

-- TopExclusion.lean
#print axioms StructureCompetition.BinaryForms.harmonic_amplitude
#print axioms StructureCompetition.BinaryForms.cost_gap
#print axioms StructureCompetition.BinaryForms.cheb_unbalanced
#print axioms StructureCompetition.BinaryForms.high_single_exclusion

-- TopTest.lean
#print axioms StructureCompetition.BinaryForms.top_nonneg
#print axioms StructureCompetition.BinaryForms.matching_wave
#print axioms StructureCompetition.BinaryForms.top_projection
#print axioms StructureCompetition.BinaryForms.top_control
#print axioms StructureCompetition.BinaryForms.Balanced.top_test
#print axioms StructureCompetition.BinaryForms.Balanced.top_bound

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

-- UnitGrid.lean
#print axioms StructureCompetition.BinaryForms.unit_grid_bound
#print axioms StructureCompetition.BinaryForms.factorial_lower
#print axioms StructureCompetition.BinaryForms.unit_grid_monic

-- Variation.lean
#print axioms StructureCompetition.BinaryForms.positive_limit_nonpos
#print axioms StructureCompetition.BinaryForms.vanishing_error
#print axioms StructureCompetition.BinaryForms.LocalMaximum.first_nonpos
#print axioms StructureCompetition.BinaryForms.LocalMaximum.first
#print axioms StructureCompetition.BinaryForms.LocalMaximum.second
#print axioms StructureCompetition.BinaryForms.LocalMaximum.rotating

-- VerticalWindow.lean
#print axioms StructureCompetition.BinaryForms.sine_chart
#print axioms StructureCompetition.BinaryForms.cosine_chart
#print axioms StructureCompetition.BinaryForms.eighth_cosine
#print axioms StructureCompetition.BinaryForms.sector_sine
#print axioms StructureCompetition.BinaryForms.vertical_sine
#print axioms StructureCompetition.BinaryForms.vertical_cosine

-- WaveEval.lean
#print axioms StructureCompetition.BinaryForms.wave_eval
#print axioms StructureCompetition.BinaryForms.padded_orthogonal
#print axioms StructureCompetition.BinaryForms.difference_lower

-- WindowDerivative.lean
#print axioms StructureCompetition.BinaryForms.LightEnergy.decay
#print axioms StructureCompetition.BinaryForms.interval_product
#print axioms StructureCompetition.BinaryForms.CriticalFrame.window_derivative

-- WindowPlane.lean
#print axioms StructureCompetition.BinaryForms.small_arg
#print axioms StructureCompetition.BinaryForms.plane_window
#print axioms StructureCompetition.BinaryForms.CriticalFrame.window_plane

-- WindowValue.lean
#print axioms StructureCompetition.BinaryForms.CriticalFrame.window_contact
#print axioms StructureCompetition.BinaryForms.window_width
#print axioms StructureCompetition.BinaryForms.CriticalFrame.window_oscillation
#print axioms StructureCompetition.BinaryForms.CriticalFrame.window_sign
