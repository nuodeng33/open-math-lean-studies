module

public import StructureCompetition.BinaryForms

-- Every public lemma and theorem in this chapter.

-- Adjacent.lean
#print axioms StructureCompetition.BinaryForms.choose_strict
#print axioms StructureCompetition.BinaryForms.adjacent_gap
#print axioms StructureCompetition.BinaryForms.slot_nonneg
#print axioms StructureCompetition.BinaryForms.slot_sum
#print axioms StructureCompetition.BinaryForms.shifted_slot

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

-- Determinant.lean
#print axioms StructureCompetition.BinaryForms.expand_quadratic
#print axioms StructureCompetition.BinaryForms.determinant_identity
#print axioms StructureCompetition.BinaryForms.independent_gap
#print axioms StructureCompetition.BinaryForms.nonreal_gap

-- Local.lean
#print axioms StructureCompetition.BinaryForms.StrictMaximum.localMax
#print axioms StructureCompetition.BinaryForms.GlobalMaximum.localMax
#print axioms StructureCompetition.BinaryForms.LocalMinimum.scale
#print axioms StructureCompetition.BinaryForms.normalized_spectral
#print axioms StructureCompetition.BinaryForms.LocalMinimum.maximum
#print axioms StructureCompetition.BinaryForms.energy_triangle
#print axioms StructureCompetition.BinaryForms.normalize_distance

-- Normalize.lean
#print axioms StructureCompetition.BinaryForms.LocalMaximum.minimum
#print axioms StructureCompetition.BinaryForms.normalized_equivalence
#print axioms StructureCompetition.BinaryForms.normalize_iff
#print axioms StructureCompetition.BinaryForms.cone_bound
#print axioms StructureCompetition.BinaryForms.projection_nearest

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
