import Ch4Geom.M005
import Ch4Geom.M012

/-! Each full dimensional semialgebraic subset of the actual union contains
the normalized projectors from a nonempty open set of gate coordinates.
The subset may vary with the simplex. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set Filter Topology
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
noncomputable section

theorem norm_union481 (s : Rank32.Shape) (u : Fin 25 → ℝ) :
    normProj25 s u ∈ OmegaUnion := by
  cases s
  · exact Or.inl (Or.inl (subset_closure (aNormProj_actual u)))
  · exact Or.inl (Or.inr (subset_closure (bNormProj_actual u)))
  · exact Or.inr (subset_closure (cNormProj_actual u))

theorem choose_gate481 {S : Set Mat33} (hs : Semi (fun P => P ∈ S))
    (ho : S ⊆ OmegaUnion) (hd : 25 ≤ dimension S) :
    ∃ (s : Rank32.Shape) (U : Set (Fin 25 → ℝ)), IsOpen U ∧ U.Nonempty ∧
      ∀ u ∈ U, normProj25 s u ∈ S ∧ normProj25 s u ∉ actualFrontierUnion := by
  let D := S \ actualFrontierUnion
  have ds : Semi (fun P => P ∈ D) := hs.and actual_frontier_union_semi.neg
  have dim : 25 ≤ dimension D := by
    by_contra! h
    have sub : S ⊆ actualFrontierUnion ∪ D := by
      intro P hp
      by_cases b : P ∈ actualFrontierUnion
      · exact Or.inl b
      exact Or.inr ⟨hp,b⟩
    have b := (dimension_subset_le sub).trans
      (dimension_union_le actual_frontier_union_semi actual_frontier_union_dim (show dimension D ≤ 24 by omega))
    omega
  have ne : D.Nonempty := by
    rcases D.eq_empty_or_nonempty with h|h
    · rw [h,dimension_empty] at dim
      omega
    exact h
  have inc : D ⊆ OmegaUnion := fun _ h => ho h.1
  obtain ⟨P,hP,_,hnh⟩ := relative_interior semi_OmegaUnion ds inc ne
    (dimension_Omega_le_25.2.2.2.2.2.2.trans dim)
  obtain ⟨W,hW,hw⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnh
  obtain ⟨V,v,hVopen,pmem⟩ := mem_nhds_iff.mp hW
  have hV : V ∩ OmegaUnion ⊆ D := fun _ hx => hw ⟨v hx.1,hx.2⟩
  have witness : ∃ (s : Rank32.Shape) (u : Fin 25 → ℝ), normProj25 s u = P := by
    rcases inc hP with (a|b)|c
    · exact ⟨.square16,actualSpaces_subset_range_normProj25 .square16
        (show P ∈ ActualSpacesA from Classical.byContradiction fun he => hP.2 (Or.inl (Or.inl ⟨a,he⟩)))⟩
    · exact ⟨.product20,actualSpaces_subset_range_normProj25 .product20
        (show P ∈ ActualSpacesB from Classical.byContradiction fun he => hP.2 (Or.inl (Or.inr ⟨b,he⟩)))⟩
    exact ⟨.product24,actualSpaces_subset_range_normProj25 .product24
      (show P ∈ ActualSpacesC from Classical.byContradiction fun he => hP.2 (Or.inr ⟨c,he⟩))⟩
  obtain ⟨s,u,hu⟩ := witness
  refine ⟨s,normProj25 s ⁻¹' V,hVopen.preimage (continuous_normProj25 s),⟨u,?_⟩,?_⟩
  · exact show normProj25 s u ∈ V by rwa [hu]
  exact fun w h => hV ⟨h,norm_union481 s w⟩

#print axioms norm_union481
#print axioms choose_gate481
end
end MultiplicationBudget.DropUnion.Twisted481
