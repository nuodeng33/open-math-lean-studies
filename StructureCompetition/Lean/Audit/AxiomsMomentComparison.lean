module

public import StructureCompetition.MomentComparison

-- Every public lemma and theorem in this chapter.

-- Contacts.lean
#print axioms StructureCompetition.MomentComparison.lower_eigen
#print axioms StructureCompetition.MomentComparison.upper_eigen
#print axioms StructureCompetition.MomentComparison.Cone.contact_bound
#print axioms StructureCompetition.MomentComparison.Cone.dual_equality
#print axioms StructureCompetition.MomentComparison.Cone.candidate_zero_iff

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

-- DualBound.lean
#print axioms StructureCompetition.MomentComparison.Upper.of_norm
#print axioms StructureCompetition.MomentComparison.orthogonal
#print axioms StructureCompetition.MomentComparison.part_norm
#print axioms StructureCompetition.MomentComparison.split_quad
#print axioms StructureCompetition.MomentComparison.Cone.point_bound
#print axioms StructureCompetition.MomentComparison.Cone.lower_bound
#print axioms StructureCompetition.MomentComparison.Cone.lower_quad
#print axioms StructureCompetition.MomentComparison.Cone.pointwise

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
