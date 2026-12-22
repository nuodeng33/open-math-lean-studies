module

public import StructureCompetition.Symmetric.LineRaw

@[expose] public section
open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}




/-- The raw-to-effective projection is genuinely a quotient map.
It factors on the nonzero-vector subdomain through the retained lines.
No openness of the whole raw projection is assumed. -/
theorem collapse_quotient (hn : 0 < n) :
    Topology.IsQuotientMap (collapse (𝕜 := 𝕜) (n := n) (m := m)) := by
  have h : collapse ∘ storedRawVal (𝕜 := 𝕜) (n := n) (m := m) =
      lineCollapse ∘ storeLines :=
    funext fun P => (lineCollapse_storeLines P).symm
  apply Topology.IsQuotientMap.of_comp continuous_storedRawVal continuous_collapse
  rw [h]
  exact (lineCollapse_quotient hn).comp
    (storeLines_open.isQuotientMap continuous_storeLines storeLines_surjective)

/-- An inactive raw slot with a stored vector prevents openness, regardless
of all other slots. This is a statement at the specified point. -/
theorem collapse_not_open_at (hn : 2 ≤ n) (P : Raw 𝕜 n m)
    (i : Fin m) (ha : (P i).1 = 0) (hv : (P i).2 ≠ 0) :
    P ∉ openLocus collapse := by
  obtain ⟨U,hu,hbad⟩ := inactive_not_open hn _ hv
  intro h
  have he : P i = (0,(P i).2) := Prod.ext ha rfl
  have hp : Function.eval i ⁻¹' U ∈ 𝓝 P :=
    (continuous_apply i).continuousAt.preimage_mem_nhds (by rwa [he])
  have hm := h _ hp
  rw [Set.range_eq_univ.mpr collapse_surjective, closure_univ, nhdsWithin_univ] at hm
  apply hbad
  have hx : mkAtom 0 (P i).2 = collapse P i := by rw [collapse, ha]
  rw [hx]
  apply mem_of_superset ((isOpenMap_eval i).image_mem_nhds hm)
  rintro _ ⟨_,⟨A,hA,rfl⟩,rfl⟩
  exact ⟨A i,hA,rfl⟩

theorem collapse_quotient_not_open (hn : 2 ≤ n) (hm : 0 < m) :
    Topology.IsQuotientMap (collapse (𝕜 := 𝕜) (n := n) (m := m)) ∧
      ¬ IsOpenMap (collapse (𝕜 := 𝕜) (n := n) (m := m)) := by
  refine ⟨collapse_quotient (by omega), fun hopen => ?_⟩
  let P : Raw 𝕜 n m := fun _ => (0, fun _ => 1)
  have hv : (P ⟨0,hm⟩).2 ≠ 0 := by
    intro he
    have := congrFun he ⟨0,by omega⟩
    simp [P] at this
  exact collapse_not_open_at hn P ⟨0,hm⟩ rfl hv
    (fun _ h => mem_nhdsWithin_of_mem_nhds (hopen.image_mem_nhds h))

end StructureCompetition.RankOneAtom
