module

public import StructureCompetition.RealProjection

-- Every public lemma and theorem in this chapter.

-- AtZero.lean
#print axioms StructureCompetition.RealProjection.real_polynomial
#print axioms StructureCompetition.RealProjection.point_continuous
#print axioms StructureCompetition.RealProjection.lower_at_zero
#print axioms StructureCompetition.RealProjection.small_positive

-- Boundary.lean
#print axioms StructureCompetition.RealProjection.regular_near
#print axioms StructureCompetition.RealProjection.Weak.neighborhood
#print axioms StructureCompetition.RealProjection.signed_derivative
#print axioms StructureCompetition.RealProjection.witness
#print axioms StructureCompetition.RealProjection.nearby_strict

-- Cells.lean
#print axioms StructureCompetition.RealProjection.Match.refl
#print axioms StructureCompetition.RealProjection.Match.symm
#print axioms StructureCompetition.RealProjection.Match.trans
#print axioms StructureCompetition.RealProjection.Match.mono
#print axioms StructureCompetition.RealProjection.Match.weak
#print axioms StructureCompetition.RealProjection.Match.transfer
#print axioms StructureCompetition.RealProjection.weak_closed
#print axioms StructureCompetition.RealProjection.value_continuous
#print axioms StructureCompetition.RealProjection.Full.member_segment
#print axioms StructureCompetition.RealProjection.Full.approach
#print axioms StructureCompetition.RealProjection.Full.cross

-- Coordinates.lean
#print axioms StructureCompetition.RealProjection.coordinate_iff
#print axioms StructureCompetition.RealProjection.table_eq
#print axioms StructureCompetition.RealProjection.finite_table
#print axioms StructureCompetition.RealProjection.forall_exists
#print axioms StructureCompetition.RealProjection.exists_forall

-- Cutoff.lean
#print axioms StructureCompetition.RealProjection.ray_sign
#print axioms StructureCompetition.RealProjection.single_cutoff
#print axioms StructureCompetition.RealProjection.larger_cutoff
#print axioms StructureCompetition.RealProjection.finite_cutoff

-- Eliminate.lean
#print axioms StructureCompetition.RealProjection.split_polynomial
#print axioms StructureCompetition.RealProjection.Agrees.symm
#print axioms StructureCompetition.RealProjection.Semi.exists_real
#print axioms StructureCompetition.RealProjection.Semi.forall_real

-- Extension.lean
#print axioms StructureCompetition.RealProjection.Projects.mono
#print axioms StructureCompetition.RealProjection.Agrees.mono
#print axioms StructureCompetition.RealProjection.Extends.of_match
#print axioms StructureCompetition.RealProjection.Extends.match_of
#print axioms StructureCompetition.RealProjection.Agrees.top
#print axioms StructureCompetition.RealProjection.Agrees.bot
#print axioms StructureCompetition.RealProjection.extend_one

-- Functions.lean
#print axioms StructureCompetition.RealProjection.IsPoly.sub
#print axioms StructureCompetition.RealProjection.IsPoly.pow
#print axioms StructureCompetition.RealProjection.IsPoly.comp
#print axioms StructureCompetition.RealProjection.IsPoly.real
#print axioms StructureCompetition.RealProjection.IsPoly.scalar
#print axioms StructureCompetition.RealProjection.IsPoly.as_map
#print axioms StructureCompetition.RealProjection.PMap.linear
#print axioms StructureCompetition.RealProjection.PMap.id
#print axioms StructureCompetition.RealProjection.PMap.comp
#print axioms StructureCompetition.RealProjection.PMap.prod
#print axioms StructureCompetition.RealProjection.PMap.fst
#print axioms StructureCompetition.RealProjection.PMap.snd

-- Growth.lean
#print axioms StructureCompetition.RealProjection.Semi.power_bound

-- Guards.lean
#print axioms StructureCompetition.RealProjection.cut_degree
#print axioms StructureCompetition.RealProjection.Agrees.leads
#print axioms StructureCompetition.RealProjection.base_smaller
#print axioms StructureCompetition.RealProjection.residue_lt
#print axioms StructureCompetition.RealProjection.pivot_sign

-- Interval.lean
#print axioms StructureCompetition.RealProjection.slope_match
#print axioms StructureCompetition.RealProjection.between_ordered
#print axioms StructureCompetition.RealProjection.between_values
#print axioms StructureCompetition.RealProjection.Full.segment

-- Layers.lean
#print axioms StructureCompetition.RealProjection.subset_pad
#print axioms StructureCompetition.RealProjection.pad_full
#print axioms StructureCompetition.RealProjection.Below.pad
#print axioms StructureCompetition.RealProjection.pad_layer
#print axioms StructureCompetition.RealProjection.full_erase
#print axioms StructureCompetition.RealProjection.below_smaller
#print axioms StructureCompetition.RealProjection.layer_smaller

-- Maps.lean
#print axioms StructureCompetition.RealProjection.PMap.const
#print axioms StructureCompetition.RealProjection.PMap.add
#print axioms StructureCompetition.RealProjection.PMap.sub
#print axioms StructureCompetition.RealProjection.PMap.smul
#print axioms StructureCompetition.RealProjection.PMap.scalar
#print axioms StructureCompetition.RealProjection.PMap.sum
#print axioms StructureCompetition.RealProjection.PMap.bilinear
#print axioms StructureCompetition.RealProjection.PMap.proj
#print axioms StructureCompetition.RealProjection.PMap.eval
#print axioms StructureCompetition.RealProjection.IsPoly.sum

-- Predicates.lean
#print axioms StructureCompetition.RealProjection.Semi.const
#print axioms StructureCompetition.RealProjection.Semi.congr
#print axioms StructureCompetition.RealProjection.Semi.neg
#print axioms StructureCompetition.RealProjection.Semi.and
#print axioms StructureCompetition.RealProjection.Semi.or
#print axioms StructureCompetition.RealProjection.Semi.imp
#print axioms StructureCompetition.RealProjection.Semi.iff
#print axioms StructureCompetition.RealProjection.Semi.all_finset
#print axioms StructureCompetition.RealProjection.Semi.all_finite
#print axioms StructureCompetition.RealProjection.Semi.some_finite
#print axioms StructureCompetition.RealProjection.Semi.preimage
#print axioms StructureCompetition.RealProjection.IsPoly.positive
#print axioms StructureCompetition.RealProjection.IsPoly.zero
#print axioms StructureCompetition.RealProjection.IsPoly.lt
#print axioms StructureCompetition.RealProjection.IsPoly.le
#print axioms StructureCompetition.RealProjection.IsPoly.eq

-- Projection.lean
#print axioms StructureCompetition.RealProjection.base_case
#print axioms StructureCompetition.RealProjection.drop
#print axioms StructureCompetition.RealProjection.project_below
#print axioms StructureCompetition.RealProjection.project

-- Quantifiers.lean
#print axioms StructureCompetition.RealProjection.Semi.exists_span
#print axioms StructureCompetition.RealProjection.Semi.exists_vector
#print axioms StructureCompetition.RealProjection.Semi.forall_vector
#print axioms StructureCompetition.RealProjection.Semi.project_fst

-- Reduction.lean
#print axioms StructureCompetition.RealProjection.lower_of_coeff
#print axioms StructureCompetition.RealProjection.shorten_lt
#print axioms StructureCompetition.RealProjection.shorten_map
#print axioms StructureCompetition.RealProjection.cancelTop_lt
#print axioms StructureCompetition.RealProjection.cancelTop_value
#print axioms StructureCompetition.RealProjection.pseudo_exists

-- RootBounds.lean
#print axioms StructureCompetition.RealProjection.coeff_uniform
#print axioms StructureCompetition.RealProjection.cauchy_estimate
#print axioms StructureCompetition.RealProjection.root_cutoff

-- Signs.lean
#print axioms StructureCompetition.RealProjection.SameSign.refl
#print axioms StructureCompetition.RealProjection.SameSign.symm
#print axioms StructureCompetition.RealProjection.SameSign.trans
#print axioms StructureCompetition.RealProjection.SameSign.zero
#print axioms StructureCompetition.RealProjection.SameSign.ne
#print axioms StructureCompetition.RealProjection.SameSign.mul
#print axioms StructureCompetition.RealProjection.SameSign.pow
#print axioms StructureCompetition.RealProjection.SameSign.inv
#print axioms StructureCompetition.RealProjection.SameSign.cancel
#print axioms StructureCompetition.RealProjection.SameSign.compatible
#print axioms StructureCompetition.RealProjection.SameSign.strict_pos
#print axioms StructureCompetition.RealProjection.SameSign.strict_neg
#print axioms StructureCompetition.RealProjection.Compatible.transfer
#print axioms StructureCompetition.RealProjection.Compatible.between
#print axioms StructureCompetition.RealProjection.Compatible.closed

-- Specialize.lean
#print axioms StructureCompetition.RealProjection.self_cut
#print axioms StructureCompetition.RealProjection.cuts_step
#print axioms StructureCompetition.RealProjection.Leads.initial
#print axioms StructureCompetition.RealProjection.Leads.step
#print axioms StructureCompetition.RealProjection.constant_zero
#print axioms StructureCompetition.RealProjection.Leads.resolve
#print axioms StructureCompetition.RealProjection.ratio_sign
#print axioms StructureCompetition.RealProjection.Leads.ends

-- Transfer.lean
#print axioms StructureCompetition.RealProjection.Control.strict
#print axioms StructureCompetition.RealProjection.Control.zero
#print axioms StructureCompetition.RealProjection.Control.lift
