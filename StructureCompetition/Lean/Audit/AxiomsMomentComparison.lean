module

public import StructureCompetition.MomentComparison

-- Every public lemma and theorem in this chapter.

-- Automatic.lean
#print axioms StructureCompetition.MomentComparison.approximates_iff
#print axioms StructureCompetition.MomentComparison.Approximates.on_closure
#print axioms StructureCompetition.MomentComparison.semialgebraic_comparison

-- Axes.lean
#print axioms StructureCompetition.MomentComparison.DefectExample.line_error
#print axioms StructureCompetition.MomentComparison.DefectExample.plane_sq
#print axioms StructureCompetition.MomentComparison.DefectExample.plane_inner
#print axioms StructureCompetition.MomentComparison.DefectExample.pair_norm
#print axioms StructureCompetition.MomentComparison.DefectExample.axes_upper
#print axioms StructureCompetition.MomentComparison.DefectExample.diagonal_contact
#print axioms StructureCompetition.MomentComparison.DefectExample.axes_error

-- Balanced.lean
#print axioms StructureCompetition.MomentComparison.Cone.mixed_covariance
#print axioms StructureCompetition.MomentComparison.Cone.all_covariances
#print axioms StructureCompetition.MomentComparison.Cone.inactive_mass

-- Closed.lean
#print axioms StructureCompetition.MomentComparison.atom_continuous
#print axioms StructureCompetition.MomentComparison.Cone.packets_compact
#print axioms StructureCompetition.MomentComparison.Cone.packets_subset
#print axioms StructureCompetition.MomentComparison.Cone.trace_cutoff
#print axioms StructureCompetition.MomentComparison.Cone.moments_closed
#print axioms StructureCompetition.MomentComparison.Cone.trace_compact

-- Comparison.lean
#print axioms StructureCompetition.MomentComparison.within_bound
#print axioms StructureCompetition.MomentComparison.closure_bound
#print axioms StructureCompetition.MomentComparison.comparison
#print axioms StructureCompetition.MomentComparison.comparison_all
#print axioms StructureCompetition.MomentComparison.qualitative
#print axioms StructureCompetition.MomentComparison.approximate
#print axioms StructureCompetition.MomentComparison.Cone.error_le_of_ratio
#print axioms StructureCompetition.MomentComparison.compare_errors

-- Conditioning.lean
#print axioms StructureCompetition.MomentComparison.power_estimate
#print axioms StructureCompetition.MomentComparison.power_transfer

-- Contacts.lean
#print axioms StructureCompetition.MomentComparison.lower_eigen
#print axioms StructureCompetition.MomentComparison.upper_eigen
#print axioms StructureCompetition.MomentComparison.Cone.contact_bound
#print axioms StructureCompetition.MomentComparison.Cone.dual_equality
#print axioms StructureCompetition.MomentComparison.Cone.candidate_zero_iff

-- CostTests.lean
#print axioms StructureCompetition.MomentComparison.mass_le_iff
#print axioms StructureCompetition.MomentComparison.semi_mass_le
#print axioms StructureCompetition.MomentComparison.semi_mass_eq

-- Covariance.lean
#print axioms StructureCompetition.MomentComparison.quad_ext
#print axioms StructureCompetition.MomentComparison.centered
#print axioms StructureCompetition.MomentComparison.second_scale
#print axioms StructureCompetition.MomentComparison.Cone.balance_shift
#print axioms StructureCompetition.MomentComparison.Cone.shift_covariance

-- Defect.lean
#print axioms StructureCompetition.MomentComparison.Defect.zero_iff
#print axioms StructureCompetition.MomentComparison.shifted_quad
#print axioms StructureCompetition.MomentComparison.Defect.shifted
#print axioms StructureCompetition.MomentComparison.Defect.lower
#print axioms StructureCompetition.MomentComparison.Defect.least_bound

-- Directions.lean
#print axioms StructureCompetition.MomentComparison.Cone.miss_nonneg
#print axioms StructureCompetition.MomentComparison.Cone.error_nonneg
#print axioms StructureCompetition.MomentComparison.Cone.miss_continuous
#print axioms StructureCompetition.MomentComparison.Cone.direction
#print axioms StructureCompetition.MomentComparison.Cone.line_distance
#print axioms StructureCompetition.MomentComparison.Cone.distance_bound
#print axioms StructureCompetition.MomentComparison.Cone.miss_lt
#print axioms StructureCompetition.MomentComparison.Cone.nearest
#print axioms StructureCompetition.MomentComparison.Cone.miss_le
#print axioms StructureCompetition.MomentComparison.Cone.worst
#print axioms StructureCompetition.MomentComparison.Cone.error_lt
#print axioms StructureCompetition.MomentComparison.Cone.denominator_pos
#print axioms StructureCompetition.MomentComparison.Cone.ratio_nonneg

-- Disk.lean
#print axioms StructureCompetition.MomentComparison.Cone.inrad_pos
#print axioms StructureCompetition.MomentComparison.Cone.inrad_sq
#print axioms StructureCompetition.MomentComparison.Cone.units_compact
#print axioms StructureCompetition.MomentComparison.Cone.negative
#print axioms StructureCompetition.MomentComparison.Cone.disk_compact
#print axioms StructureCompetition.MomentComparison.Cone.disk_convex
#print axioms StructureCompetition.MomentComparison.Cone.disk_small
#print axioms StructureCompetition.MomentComparison.Cone.disk_upper
#print axioms StructureCompetition.MomentComparison.Cone.polar_test
#print axioms StructureCompetition.MomentComparison.Cone.polar_radius
#print axioms StructureCompetition.MomentComparison.Cone.disk_contains
#print axioms StructureCompetition.MomentComparison.Cone.disk_nhds
#print axioms StructureCompetition.MomentComparison.Cone.gauge_ge
#print axioms StructureCompetition.MomentComparison.Cone.gauge_le

-- Distance.lean
#print axioms StructureCompetition.MomentComparison.mix_mem
#print axioms StructureCompetition.MomentComparison.mix_psd
#print axioms StructureCompetition.MomentComparison.Cone.distance_le
#print axioms StructureCompetition.MomentComparison.Cone.le_distance
#print axioms StructureCompetition.MomentComparison.Cone.distance_nonneg
#print axioms StructureCompetition.MomentComparison.Cone.testing_distance
#print axioms StructureCompetition.MomentComparison.Cone.lower_at_worst
#print axioms StructureCompetition.MomentComparison.Cone.cover_density
#print axioms StructureCompetition.MomentComparison.Cone.distance_bound_density
#print axioms StructureCompetition.MomentComparison.Cone.distance_maxima

-- Distribution.lean
#print axioms StructureCompetition.MomentComparison.atom_scale
#print axioms StructureCompetition.MomentComparison.atom_zero
#print axioms StructureCompetition.MomentComparison.Cone.carrier_zero
#print axioms StructureCompetition.MomentComparison.Cone.moments_samples
#print axioms StructureCompetition.MomentComparison.Cone.moments_probability

-- DualBound.lean
#print axioms StructureCompetition.MomentComparison.Upper.of_norm
#print axioms StructureCompetition.MomentComparison.orthogonal
#print axioms StructureCompetition.MomentComparison.part_norm
#print axioms StructureCompetition.MomentComparison.split_quad
#print axioms StructureCompetition.MomentComparison.Cone.point_bound
#print axioms StructureCompetition.MomentComparison.Cone.lower_bound
#print axioms StructureCompetition.MomentComparison.Cone.lower_quad
#print axioms StructureCompetition.MomentComparison.Cone.pointwise

-- DualCone.lean
#print axioms StructureCompetition.MomentComparison.in_moments_iff
#print axioms StructureCompetition.MomentComparison.preserves_dual
#print axioms StructureCompetition.MomentComparison.PSD.kills
#print axioms StructureCompetition.MomentComparison.quad_sum
#print axioms StructureCompetition.MomentComparison.psd_in_line
#print axioms StructureCompetition.MomentComparison.rank_one_iff

-- Entry.lean
#print axioms StructureCompetition.MomentComparison.semi_valid
#print axioms StructureCompetition.MomentComparison.poly_contribution
#print axioms StructureCompetition.MomentComparison.realize_entries

-- ExactData.lean
#print axioms StructureCompetition.MomentComparison.exactFamily_semi
#print axioms StructureCompetition.MomentComparison.exactFamily_controlled
#print axioms StructureCompetition.MomentComparison.psd_data
#print axioms StructureCompetition.MomentComparison.within_data

-- ExactTransfer.lean
#print axioms StructureCompetition.MomentComparison.exact_generation
#print axioms StructureCompetition.MomentComparison.semi_sphere
#print axioms StructureCompetition.MomentComparison.semialgebraic_exact

-- Excess.lean
#print axioms StructureCompetition.MomentComparison.Cone.candidate_trace
#print axioms StructureCompetition.MomentComparison.Cone.excess_identity
#print axioms StructureCompetition.MomentComparison.Cone.lower_candidate
#print axioms StructureCompetition.MomentComparison.Cone.excess_lower
#print axioms StructureCompetition.MomentComparison.Cone.ratio_lt
#print axioms StructureCompetition.MomentComparison.Cone.excess_control
#print axioms StructureCompetition.MomentComparison.Cone.optimal_structure

-- Expectation.lean
#print axioms StructureCompetition.MomentComparison.moment_integrable
#print axioms StructureCompetition.MomentComparison.integrate_linear
#print axioms StructureCompetition.MomentComparison.eval_integrable
#print axioms StructureCompetition.MomentComparison.moment_trace
#print axioms StructureCompetition.MomentComparison.moment_mem
#print axioms StructureCompetition.MomentComparison.first_integrable
#print axioms StructureCompetition.MomentComparison.square_integral
#print axioms StructureCompetition.MomentComparison.moment_dominates

-- Extremal.lean
#print axioms StructureCompetition.MomentComparison.outer_apply
#print axioms StructureCompetition.MomentComparison.quad_outer
#print axioms StructureCompetition.MomentComparison.quad_scale
#print axioms StructureCompetition.MomentComparison.outer_self
#print axioms StructureCompetition.MomentComparison.Dual.self
#print axioms StructureCompetition.MomentComparison.Cone.candidate_quad
#print axioms StructureCompetition.MomentComparison.Cone.candidate_self
#print axioms StructureCompetition.MomentComparison.Cone.candidate_dual
#print axioms StructureCompetition.MomentComparison.Cone.ratio_mul
#print axioms StructureCompetition.MomentComparison.Cone.candidate_value
#print axioms StructureCompetition.MomentComparison.Cone.dual_op_le
#print axioms StructureCompetition.MomentComparison.Cone.ratio_le_one
#print axioms StructureCompetition.MomentComparison.Cone.candidate_norm
#print axioms StructureCompetition.MomentComparison.Cone.scaled_properties
#print axioms StructureCompetition.MomentComparison.Cone.candidate_least
#print axioms StructureCompetition.MomentComparison.Cone.dual_max
#print axioms StructureCompetition.MomentComparison.Cone.dual_max_unit

-- Gauge.lean
#print axioms StructureCompetition.MomentComparison.Cone.gauge_pos_unit
#print axioms StructureCompetition.MomentComparison.Cone.gauge_in_disk
#print axioms StructureCompetition.MomentComparison.Cone.gauge_bound
#print axioms StructureCompetition.MomentComparison.Cone.gauge_worst
#print axioms StructureCompetition.MomentComparison.Cone.inverse_radius
#print axioms StructureCompetition.MomentComparison.Cone.gauge_sq_le
#print axioms StructureCompetition.MomentComparison.Cone.maximum_gauge
#print axioms StructureCompetition.MomentComparison.Cone.gauge_mixture

-- Hull.lean
#print axioms StructureCompetition.MomentComparison.finite_mixture
#print axioms StructureCompetition.MomentComparison.compact_mixSet
#print axioms StructureCompetition.MomentComparison.compact_hull

-- Induced.lean
#print axioms StructureCompetition.MomentComparison.mass_bound
#print axioms StructureCompetition.MomentComparison.mass_le_on
#print axioms StructureCompetition.MomentComparison.mass_nonneg
#print axioms StructureCompetition.MomentComparison.nuclear_map
#print axioms StructureCompetition.MomentComparison.mass_minimal
#print axioms StructureCompetition.MomentComparison.pull_norm

-- Laws.lean
#print axioms StructureCompetition.MomentComparison.probability_law
#print axioms StructureCompetition.MomentComparison.law_supported
#print axioms StructureCompetition.MomentComparison.law_integrable
#print axioms StructureCompetition.MomentComparison.law_integral

-- Mixed.lean
#print axioms StructureCompetition.MomentComparison.Cone.mixed_of_optimal
#print axioms StructureCompetition.MomentComparison.Cone.Mixed.optimal
#print axioms StructureCompetition.MomentComparison.Cone.optimal_iff
#print axioms StructureCompetition.MomentComparison.Cone.exists_mixed

-- Moments.lean
#print axioms StructureCompetition.MomentComparison.Cone.moments_zero
#print axioms StructureCompetition.MomentComparison.Cone.moments_add
#print axioms StructureCompetition.MomentComparison.Cone.moments_scale
#print axioms StructureCompetition.MomentComparison.Cone.moments_convex
#print axioms StructureCompetition.MomentComparison.Cone.atom_mem
#print axioms StructureCompetition.MomentComparison.Cone.positive_iff
#print axioms StructureCompetition.MomentComparison.Cone.observation
#print axioms StructureCompetition.MomentComparison.Cone.moments_psd
#print axioms StructureCompetition.MomentComparison.Cone.finite_moments
#print axioms StructureCompetition.MomentComparison.preserves_iff
#print axioms StructureCompetition.MomentComparison.Preserves.pull_positive
#print axioms StructureCompetition.MomentComparison.Preserves.lower

-- Noise.lean
#print axioms StructureCompetition.MomentComparison.Cone.polar_output
#print axioms StructureCompetition.MomentComparison.Cone.polar_moment
#print axioms StructureCompetition.MomentComparison.Cone.dominates_trace
#print axioms StructureCompetition.MomentComparison.Cone.gauge_lower
#print axioms StructureCompetition.MomentComparison.Cone.best_noise

-- Nuclear.lean
#print axioms StructureCompetition.MomentComparison.nuclear_nonneg
#print axioms StructureCompetition.MomentComparison.PSD.nuclear_eq
#print axioms StructureCompetition.MomentComparison.nuclear_atom
#print axioms StructureCompetition.MomentComparison.observe_le
#print axioms StructureCompetition.MomentComparison.observe_unit
#print axioms StructureCompetition.MomentComparison.nuclear_attained
#print axioms StructureCompetition.MomentComparison.nuclear_max
#print axioms StructureCompetition.MomentComparison.nuclear_add
#print axioms StructureCompetition.MomentComparison.nuclear_scale
#print axioms StructureCompetition.MomentComparison.nuclear_eq_zero
#print axioms StructureCompetition.MomentComparison.norm_le_nuclear
#print axioms StructureCompetition.MomentComparison.nuclear_le_norm
#print axioms StructureCompetition.MomentComparison.nuclear_sub
#print axioms StructureCompetition.MomentComparison.nuclear_neg
#print axioms StructureCompetition.MomentComparison.nuclear_continuous

-- NuclearTests.lean
#print axioms StructureCompetition.MomentComparison.nuclear_le_iff
#print axioms StructureCompetition.MomentComparison.nuclear_lt_iff
#print axioms StructureCompetition.MomentComparison.semi_nuclear_le
#print axioms StructureCompetition.MomentComparison.semi_nuclear_lt
#print axioms StructureCompetition.MomentComparison.semi_sym_eq

-- Orientation.lean
#print axioms StructureCompetition.MomentComparison.Cone.orient
#print axioms StructureCompetition.MomentComparison.Cone.orient_zero
#print axioms StructureCompetition.MomentComparison.Cone.second_action
#print axioms StructureCompetition.MomentComparison.Cone.mixed_of_data

-- Parts.lean
#print axioms StructureCompetition.MomentComparison.plus_psd
#print axioms StructureCompetition.MomentComparison.minus_psd
#print axioms StructureCompetition.MomentComparison.decomposition
#print axioms StructureCompetition.MomentComparison.tr_diagonal
#print axioms StructureCompetition.MomentComparison.nuclear_parts
#print axioms StructureCompetition.MomentComparison.PSD.zero_of_trace
#print axioms StructureCompetition.MomentComparison.observe_combination
#print axioms StructureCompetition.MomentComparison.observe_sum

-- Physical.lean
#print axioms StructureCompetition.MomentComparison.interior_closure_convex
#print axioms StructureCompetition.MomentComparison.Cone.Physical.units_dense
#print axioms StructureCompetition.MomentComparison.Cone.Physical.disk_inside
#print axioms StructureCompetition.MomentComparison.Cone.Physical.exact_energy
#print axioms StructureCompetition.MomentComparison.Cone.Physical.sampling_infimum

-- PolynomialTests.lean
#print axioms StructureCompetition.MomentComparison.poly_inner
#print axioms StructureCompetition.MomentComparison.poly_norm_sq
#print axioms StructureCompetition.MomentComparison.semi_unit
#print axioms StructureCompetition.MomentComparison.poly_atom
#print axioms StructureCompetition.MomentComparison.poly_action
#print axioms StructureCompetition.MomentComparison.poly_observe
#print axioms StructureCompetition.MomentComparison.semi_contraction

-- Power.lean
#print axioms StructureCompetition.MomentComparison.Envelope.half
#print axioms StructureCompetition.MomentComparison.Envelope.compare
#print axioms StructureCompetition.MomentComparison.Envelope.transfer
#print axioms StructureCompetition.MomentComparison.Envelope.explicit

-- Rayleigh.lean
#print axioms StructureCompetition.MomentComparison.quad_continuous
#print axioms StructureCompetition.MomentComparison.quad_smul
#print axioms StructureCompetition.MomentComparison.quad_normalize
#print axioms StructureCompetition.MomentComparison.quad_norm
#print axioms StructureCompetition.MomentComparison.least_le
#print axioms StructureCompetition.MomentComparison.le_greatest
#print axioms StructureCompetition.MomentComparison.least_attained
#print axioms StructureCompetition.MomentComparison.spectral_bounds
#print axioms StructureCompetition.MomentComparison.eigen_at_min
#print axioms StructureCompetition.MomentComparison.eigen_least
#print axioms StructureCompetition.MomentComparison.op_le

-- Reduction.lean
#print axioms StructureCompetition.MomentComparison.Conic.zero
#print axioms StructureCompetition.MomentComparison.Conic.generator
#print axioms StructureCompetition.MomentComparison.Conic.add
#print axioms StructureCompetition.MomentComparison.Conic.scale
#print axioms StructureCompetition.MomentComparison.Conic.convex
#print axioms StructureCompetition.MomentComparison.Conic.relation
#print axioms StructureCompetition.MomentComparison.Conic.reduce
#print axioms StructureCompetition.MomentComparison.Conic.thin
#print axioms StructureCompetition.MomentComparison.Conic.bounded
#print axioms StructureCompetition.MomentComparison.Conic.sum
#print axioms StructureCompetition.MomentComparison.Conic.of_generators

-- Reverse.lean
#print axioms StructureCompetition.MomentComparison.select_term
#print axioms StructureCompetition.MomentComparison.reveals_of_piece
#print axioms StructureCompetition.MomentComparison.reveals_of_sum
#print axioms StructureCompetition.MomentComparison.reveals_exact
#print axioms StructureCompetition.MomentComparison.reveals_closure
#print axioms StructureCompetition.MomentComparison.reverse_distance

-- Sampling.lean
#print axioms StructureCompetition.MomentComparison.Cone.sampling_lower
#print axioms StructureCompetition.MomentComparison.Cone.energies_of_mixture
#print axioms StructureCompetition.MomentComparison.Cone.sampling_minimum

-- Second.lean
#print axioms StructureCompetition.MomentComparison.quad_add
#print axioms StructureCompetition.MomentComparison.quad_sub
#print axioms StructureCompetition.MomentComparison.second_quad
#print axioms StructureCompetition.MomentComparison.second_trace
#print axioms StructureCompetition.MomentComparison.square_mean
#print axioms StructureCompetition.MomentComparison.second_mem
#print axioms StructureCompetition.MomentComparison.second_dom
#print axioms StructureCompetition.MomentComparison.second_known

-- SemiCone.lean
#print axioms StructureCompetition.MomentComparison.semi_triple_eq
#print axioms StructureCompetition.MomentComparison.semi_realizes
#print axioms StructureCompetition.MomentComparison.semi_dataCone

-- SemiTests.lean
#print axioms StructureCompetition.MomentComparison.semi_good_data
#print axioms StructureCompetition.MomentComparison.semi_tests
#print axioms StructureCompetition.MomentComparison.Generates.envelope

-- SmallDefect.lean
#print axioms StructureCompetition.MomentComparison.DefectExample.tiny_graph
#print axioms StructureCompetition.MomentComparison.DefectExample.family_semi
#print axioms StructureCompetition.MomentComparison.DefectExample.point_generation
#print axioms StructureCompetition.MomentComparison.DefectExample.small_unweighted
#print axioms StructureCompetition.MomentComparison.DefectExample.trace_price
#print axioms StructureCompetition.MomentComparison.DefectExample.weighted_lower
#print axioms StructureCompetition.MomentComparison.DefectExample.weighted_fails

-- Spectral.lean
#print axioms StructureCompetition.MomentComparison.action_apply
#print axioms StructureCompetition.MomentComparison.action_atom
#print axioms StructureCompetition.MomentComparison.axis_apply
#print axioms StructureCompetition.MomentComparison.axis_quad
#print axioms StructureCompetition.MomentComparison.diagonal_apply
#print axioms StructureCompetition.MomentComparison.diagonal_axis
#print axioms StructureCompetition.MomentComparison.diagonal_quad
#print axioms StructureCompetition.MomentComparison.diagonal_norm
#print axioms StructureCompetition.MomentComparison.spectral
#print axioms StructureCompetition.MomentComparison.observe_spectral
#print axioms StructureCompetition.MomentComparison.tr_spectral
#print axioms StructureCompetition.MomentComparison.PSD.atom
#print axioms StructureCompetition.MomentComparison.PSD.iff
#print axioms StructureCompetition.MomentComparison.PSD.trace
#print axioms StructureCompetition.MomentComparison.PSD.lower

-- TraceEquality.lean
#print axioms StructureCompetition.MomentComparison.PSD.equality_axes
#print axioms StructureCompetition.MomentComparison.PSD.range_eigen
#print axioms StructureCompetition.MomentComparison.PSD.least_of_equality
#print axioms StructureCompetition.MomentComparison.zero_images

-- TraceMap.lean
#print axioms StructureCompetition.MomentComparison.DefectExample.tiny_apply
#print axioms StructureCompetition.MomentComparison.DefectExample.tiny_unit
#print axioms StructureCompetition.MomentComparison.DefectExample.tiny_norm
#print axioms StructureCompetition.MomentComparison.DefectExample.tiny_mass
#print axioms StructureCompetition.MomentComparison.DefectExample.tiny_defect
#print axioms StructureCompetition.MomentComparison.DefectExample.family_controlled

-- TracePair.lean
#print axioms StructureCompetition.MomentComparison.Cone.dual_compact
#print axioms StructureCompetition.MomentComparison.Sym.self
#print axioms StructureCompetition.MomentComparison.atom_val
#print axioms StructureCompetition.MomentComparison.observe_apply
#print axioms StructureCompetition.MomentComparison.observe_atom
#print axioms StructureCompetition.MomentComparison.observe_id
#print axioms StructureCompetition.MomentComparison.tr_atom
#print axioms StructureCompetition.MomentComparison.tracePair_inj
#print axioms StructureCompetition.MomentComparison.observe_pull
#print axioms StructureCompetition.MomentComparison.quad_pull

-- Transport.lean
#print axioms StructureCompetition.MomentComparison.contact_image
#print axioms StructureCompetition.MomentComparison.pull_upper
#print axioms StructureCompetition.MomentComparison.sends_contacts
#print axioms StructureCompetition.MomentComparison.term_equality
#print axioms StructureCompetition.MomentComparison.transport_equality

-- Triple.lean
#print axioms StructureCompetition.MomentComparison.triple_sum
#print axioms StructureCompetition.MomentComparison.Realizes.mem
#print axioms StructureCompetition.MomentComparison.reduce_triple
#print axioms StructureCompetition.MomentComparison.representation_iff

-- Uniform.lean
#print axioms StructureCompetition.MomentComparison.goodData.mono
#print axioms StructureCompetition.MomentComparison.Tests.mono
#print axioms StructureCompetition.MomentComparison.open_good
#print axioms StructureCompetition.MomentComparison.Generates.on_closure
#print axioms StructureCompetition.MomentComparison.Generates.uniform
#print axioms StructureCompetition.MomentComparison.Generates.uniform_on

-- Weighted.lean
#print axioms StructureCompetition.MomentComparison.Controlled.bounds
#print axioms StructureCompetition.MomentComparison.Controlled.trace_le
#print axioms StructureCompetition.MomentComparison.defect_estimate
#print axioms StructureCompetition.MomentComparison.defect_bound
