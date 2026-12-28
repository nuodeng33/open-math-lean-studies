module

public import StructureCompetition.SemiGeometry.Dimension

/-! Semialgebraic sets with interior in their closure and regular patches of a map. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable {S U : Set E}

lemma uniform_patch (h : Semi (fun x => x ∈ S)) (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ (V ⊆ S ∨ Disjoint V S) := by
  obtain ⟨V,hv,hv',⟨x,hx⟩,hh⟩ :=
    uniform_truth h ho (L := univ) (by rwa [inter_univ])
  rw [inter_univ] at hh hx
  refine ⟨V,hv,hv',⟨x,hx⟩,?_⟩
  by_cases hs : x ∈ S
  · exact Or.inl fun y hy => (hh x hx y hy).mp hs
  exact Or.inr (Set.disjoint_left.mpr fun y hy hy' => hs ((hh x hx y hy).mpr hy'))

theorem interior_of_closure (h : Semi (fun x => x ∈ S))
    (hc : (interior (closure S)).Nonempty) : (interior S).Nonempty := by
  obtain ⟨V,hv,ho,hn,h'⟩ := uniform_patch h isOpen_interior hc
  rcases h' with h'|h'
  · exact hn.mono (interior_maximal h' ho)
  obtain ⟨v,hh⟩ := hn
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp (interior_subset (hv hh)) V ho hh
  exact (Set.disjoint_left.mp h' hy hy').elim

theorem closure_dimension (h : Semi (fun x => x ∈ S)) (hs : S.Nonempty) :
    dimension (closure S) = dimension S := by
  refine le_antisymm ?_ (dim_mono hs subset_closure)
  obtain ⟨g,hg⟩ := realized hs.closure
  have hc := image_closure_subset_closure_image g.continuous_of_finiteDimensional (s := S)
  exact ShowsDim.le ⟨g,interior_of_closure (semi_image h (PMap.linear g))
    (hg.mono (interior_mono hc))⟩

omit [FiniteDimensional ℝ E] in
lemma Covered.semi {P : Set E → Prop} (h : Covered P S)
    (hp : ∀ A, P A → Semi (fun x => x ∈ A)) : Semi (fun x => x ∈ S) := by
  induction h with
  | empty => exact Semi.const False
  | single ha => exact hp _ ha
  | union _ _ i j => exact i.or j

lemma Covered.interior {P : Set E → Prop} (h : Covered P S)
    (hp : ∀ A, P A → Semi (fun x => x ∈ A)) (hn : (interior S).Nonempty) :
    ∃ A, P A ∧ (interior A).Nonempty := by
  induction h with
  | empty => simp at hn
  | single ha => exact ⟨_,ha,hn⟩
  | @union A B hA _ i j =>
    obtain ⟨V,hv,ho,hv',hd⟩ := uniform_patch (hA.semi hp) isOpen_interior hn
    rcases hd with hd|hd
    · exact i (hv'.mono (interior_maximal hd ho))
    exact j (hv'.mono (interior_maximal (fun x hx =>
      (show x ∈ A ∪ B from interior_subset (hv hx)).resolve_left
        (Set.disjoint_left.mp hd hx)) ho))

theorem section_patch (h : Semi (fun x => x ∈ S)) (g : E →ₗ[ℝ] F)
    (hi : (interior (g '' S)).Nonempty) :
    ∃ U : Set F, IsOpen U ∧ U.Nonempty ∧
      ∃ f : F → E, ContinuousOn f U ∧ ∀ v ∈ U, f v ∈ S ∧ g (f v) = v := by
  let R : Set (F × E) := {z | z.2 ∈ S ∧ g z.2 = z.1}
  have hR : Semi (fun z => z ∈ R) := semi_restricted_graph h (PMap.linear g)
  have he : Prod.fst '' R = g '' S := by
    ext x
    constructor
    · rintro ⟨⟨y,z⟩,⟨hz,hy⟩,rfl⟩
      exact ⟨_,hz,hy⟩
    rintro ⟨y,hy,rfl⟩
    exact ⟨(g y,y),⟨hy,rfl⟩,rfl⟩
  rw [← he] at hi
  obtain ⟨A,⟨_,f,hf,hf'⟩,ha⟩ :=
    Covered.interior (vector_sections hR) (fun _ hh => hh.1) hi
  exact ⟨_,isOpen_interior,ha,f,hf.mono interior_subset,fun _ hv => hf' _ (interior_subset hv)⟩

end

end StructureCompetition.SemiGeometry
