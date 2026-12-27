import StructureCompetition.Triangulation.Induction
import Ch4Geom.M005
import Ch4Geom.M038

/-! Uncompiled geometric inputs for the twisted group in §4.7.
The marked realization covers the two original sets. Its entire ambient
polyhedron can be larger than the preimage of the compact union. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
open StructureCompetition.Triangulation
noncomputable section

def markedSets : Bool → Set Mat33
  | false => OmegaUnion
  | true => DropLocusUnion

theorem actualPair_has_marking :
    ∃ (V : Type) (_ : Fintype V) (_ : PartialOrder V),
      Nonempty (FlagRealization markedSets V) := by
  apply canMark Mat33 markedSets
  · intro b
    cases b
    · exact isCompact_OmegaUnion.isBounded
    · exact isCompact_DropLocusUnion.isBounded
  · intro b
    cases b
    · exact semi_OmegaUnion
    · exact semi_DropLocusUnion

theorem actualDrop_frontier : DropLocusUnion ⊆ actualFrontierUnion := by
  intro P hp
  have hD := hp.2
  rcases hp.1 with (ha | hb) | hc
  · refine Or.inl (Or.inl ⟨ha, ?_⟩)
    intro h
    obtain ⟨u, hu⟩ := actualSpaces_subset_range_normProj25 .square16 h
    exact actualNorm_not_drop .square16 u (hu.symm ▸ hD)
  · refine Or.inl (Or.inr ⟨hb, ?_⟩)
    intro h
    obtain ⟨u, hu⟩ := actualSpaces_subset_range_normProj25 .product20 h
    exact actualNorm_not_drop .product20 u (hu.symm ▸ hD)
  · refine Or.inr ⟨hc, ?_⟩
    intro h
    obtain ⟨u, hu⟩ := actualSpaces_subset_range_normProj25 .product24 h
    exact actualNorm_not_drop .product24 u (hu.symm ▸ hD)

theorem actualPair_dimensions :
    dimension OmegaUnion ≤ 25 ∧ dimension DropLocusUnion ≤ 24 :=
  ⟨dimension_Omega_le_25.2.2.2.2.2.2,
   (dimension_subset_le actualDrop_frontier).trans actual_frontier_union_dim⟩

#print axioms actualPair_has_marking
#print axioms actualDrop_frontier
#print axioms actualPair_dimensions
end
end MultiplicationBudget.DropUnion.Twisted481
