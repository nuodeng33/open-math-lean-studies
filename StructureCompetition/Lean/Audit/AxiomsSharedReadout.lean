module

public import StructureCompetition.SharedReadout

-- Every public lemma and theorem in this chapter.

-- Angles.lean
#print axioms StructureCompetition.SharedReadout.radius_pos
#print axioms StructureCompetition.SharedReadout.radius_antitone
#print axioms StructureCompetition.SharedReadout.radius_le_half_pi
#print axioms StructureCompetition.SharedReadout.sin_radius_pos
#print axioms StructureCompetition.SharedReadout.sin_radius_antitone
#print axioms StructureCompetition.SharedReadout.first_zero_bound
#print axioms StructureCompetition.SharedReadout.product_zero_bound

-- Density.lean
#print axioms StructureCompetition.SharedReadout.sigma_nonneg
#print axioms StructureCompetition.SharedReadout.sigma_le_one
#print axioms StructureCompetition.SharedReadout.sigma_eq
#print axioms StructureCompetition.SharedReadout.sigma_lower
#print axioms StructureCompetition.SharedReadout.incident_ne
#print axioms StructureCompetition.SharedReadout.density_le
#print axioms StructureCompetition.SharedReadout.density_lower
#print axioms StructureCompetition.SharedReadout.density_pos
#print axioms StructureCompetition.SharedReadout.density_le_one
#print axioms StructureCompetition.SharedReadout.density_periodic
#print axioms StructureCompetition.SharedReadout.scaleOf_continuous
#print axioms StructureCompetition.SharedReadout.scaleOf_eq
#print axioms StructureCompetition.SharedReadout.density_attained
#print axioms StructureCompetition.SharedReadout.density_near

-- Envelope.lean
#print axioms StructureCompetition.SharedReadout.envelope_le
#print axioms StructureCompetition.SharedReadout.grass_nonempty
#print axioms StructureCompetition.SharedReadout.envelope_lower
#print axioms StructureCompetition.SharedReadout.envelope_pos
#print axioms StructureCompetition.SharedReadout.envelope_le_density
#print axioms StructureCompetition.SharedReadout.envelope_mono
#print axioms StructureCompetition.SharedReadout.envelope_compare
#print axioms StructureCompetition.SharedReadout.envelope_continuous
#print axioms StructureCompetition.SharedReadout.envelope_tendsto

-- Frame.lean
#print axioms StructureCompetition.SharedReadout.direction_mem
#print axioms StructureCompetition.SharedReadout.direction_unit
#print axioms StructureCompetition.SharedReadout.tangent_mem
#print axioms StructureCompetition.SharedReadout.tangent_unit
#print axioms StructureCompetition.SharedReadout.tangent_eq
#print axioms StructureCompetition.SharedReadout.direction_neg
#print axioms StructureCompetition.SharedReadout.rotate
#print axioms StructureCompetition.SharedReadout.direction_continuous
#print axioms StructureCompetition.SharedReadout.projective_direction
#print axioms StructureCompetition.SharedReadout.polar
#print axioms StructureCompetition.SharedReadout.decompose_target

-- Grass.lean
#print axioms StructureCompetition.SharedReadout.subset_grass
#print axioms StructureCompetition.SharedReadout.projection_norm_le
#print axioms StructureCompetition.SharedReadout.projectors_compact
#print axioms StructureCompetition.SharedReadout.projector_range
#print axioms StructureCompetition.SharedReadout.range_in_grass
#print axioms StructureCompetition.SharedReadout.projector_image
#print axioms StructureCompetition.SharedReadout.grass_idem
#print axioms StructureCompetition.SharedReadout.gap_loss
#print axioms StructureCompetition.SharedReadout.gap_residual
#print axioms StructureCompetition.SharedReadout.same_rank_near
#print axioms StructureCompetition.SharedReadout.grass_iff_same_rank
#print axioms StructureCompetition.SharedReadout.grass_preserves_prefix

-- Lower.lean
#print axioms StructureCompetition.SharedReadout.unit_maximizer
#print axioms StructureCompetition.SharedReadout.supporting_normal
#print axioms StructureCompetition.SharedReadout.hard_target
#print axioms StructureCompetition.SharedReadout.worst_lower
#print axioms StructureCompetition.SharedReadout.width_lower
#print axioms StructureCompetition.SharedReadout.width_pos

-- Model.lean
#print axioms StructureCompetition.SharedReadout.loss_nonneg
#print axioms StructureCompetition.SharedReadout.loss_le_dist
#print axioms StructureCompetition.SharedReadout.loss_le_norm
#print axioms StructureCompetition.SharedReadout.loss_of_mem
#print axioms StructureCompetition.SharedReadout.chooseLoss_nonneg
#print axioms StructureCompetition.SharedReadout.chooseLoss_le
#print axioms StructureCompetition.SharedReadout.chooseLoss_le_worst
#print axioms StructureCompetition.SharedReadout.worst_nonneg
#print axioms StructureCompetition.SharedReadout.worst_le
#print axioms StructureCompetition.SharedReadout.width_nonneg
#print axioms StructureCompetition.SharedReadout.width_le_worst
#print axioms StructureCompetition.SharedReadout.width_le_one
#print axioms StructureCompetition.SharedReadout.width_antitone_family
#print axioms StructureCompetition.SharedReadout.adaptive_zero
#print axioms StructureCompetition.SharedReadout.norm_residual
#print axioms StructureCompetition.SharedReadout.loss_le_residual
#print axioms StructureCompetition.SharedReadout.loss_le_residual_unit
#print axioms StructureCompetition.SharedReadout.width_one_le_norm
#print axioms StructureCompetition.SharedReadout.worst_one
#print axioms StructureCompetition.SharedReadout.width_one_eq

-- Optimize.lean
#print axioms StructureCompetition.SharedReadout.worst_stable
#print axioms StructureCompetition.SharedReadout.approximate_list
#print axioms StructureCompetition.SharedReadout.width_grass
#print axioms StructureCompetition.SharedReadout.adaptive_grass
#print axioms StructureCompetition.SharedReadout.projectorWorst_lipschitz
#print axioms StructureCompetition.SharedReadout.optimal_list
#print axioms StructureCompetition.SharedReadout.near_optimal_list
#print axioms StructureCompetition.SharedReadout.width_zero_iff

-- Spectrum.lean
#print axioms StructureCompetition.SharedReadout.loss_defect
#print axioms StructureCompetition.SharedReadout.loss_zero_iff
#print axioms StructureCompetition.SharedReadout.loss_continuous
#print axioms StructureCompetition.SharedReadout.residual_le_one
#print axioms StructureCompetition.SharedReadout.residual_mono
#print axioms StructureCompetition.SharedReadout.prefix_residual
#print axioms StructureCompetition.SharedReadout.closest_exists
#print axioms StructureCompetition.SharedReadout.closest_lower
#print axioms StructureCompetition.SharedReadout.tangent_orthogonal
#print axioms StructureCompetition.SharedReadout.closest_orthogonal
#print axioms StructureCompetition.SharedReadout.closest_tangent
#print axioms StructureCompetition.SharedReadout.singular_formula
#print axioms StructureCompetition.SharedReadout.singular_lower
#print axioms StructureCompetition.SharedReadout.incidence

-- Upper.lean
#print axioms StructureCompetition.SharedReadout.midpoint_mesh
#print axioms StructureCompetition.SharedReadout.sin_bound
#print axioms StructureCompetition.SharedReadout.direction_mesh
#print axioms StructureCompetition.SharedReadout.family_exists
#print axioms StructureCompetition.SharedReadout.adaptive_through
#print axioms StructureCompetition.SharedReadout.chooseLoss_attained
#print axioms StructureCompetition.SharedReadout.loss_norm
#print axioms StructureCompetition.SharedReadout.loss_add_smul
#print axioms StructureCompetition.SharedReadout.loss_smul
#print axioms StructureCompetition.SharedReadout.loss_incident
#print axioms StructureCompetition.SharedReadout.worst_from_circle
#print axioms StructureCompetition.SharedReadout.worst_circle_iff
#print axioms StructureCompetition.SharedReadout.equal_list
#print axioms StructureCompetition.SharedReadout.width_upper
#print axioms StructureCompetition.SharedReadout.two_dimensional

-- Zone.lean
#print axioms StructureCompetition.SharedReadout.norm_arc
#print axioms StructureCompetition.SharedReadout.arc_inner
#print axioms StructureCompetition.SharedReadout.equal_zones
