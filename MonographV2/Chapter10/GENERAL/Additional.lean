import FinalConsumer
open Set Filter Topology
namespace MF01.General
noncomputable section
variable {P Y : Type*} [TopologicalSpace P] [MetricSpace Y]

theorem component_closed_outputs {ι : Type*} [Finite ι] (G : ι → Set P)
    (hc : ∀ i, IsConnected (G i)) (hd : Dense (⋃ i,G i))
    (f : P → Y) (hf : Continuous f) (B : Bool → Set Y) (sgn : ι → Bool)
    (hcl : ∀ i, closure (f '' G i) = B (sgn i))
    {S : Set P} (hS : (⋃ i,G i) ⊆ S) {x : P} (hx : x ∈ S) :
    closure (f '' connectedComponentIn S x) = B false ∨
    closure (f '' connectedComponentIn S x) = B true ∨
    closure (f '' connectedComponentIn S x) = B false ∪ B true := by
  let C := connectedComponentIn S x
  have hBclosed (i : ι) : IsClosed (B (sgn i)) := hcl i ▸ isClosed_closure
  let T : Set Bool := {b | ∃ i, sgn i = b ∧ G i ⊆ C}
  have hneT : T.Nonempty := by
    obtain ⟨i,hi⟩ := component_contains_cell G hc hd hS hx
    exact ⟨sgn i,i,rfl,hi⟩
  have hB (b : Bool) (hb : b ∈ T) : B b ⊆ closure (f '' C) := by
    obtain ⟨i,rfl,hi⟩ := hb
    rw [← hcl i]
    exact closure_mono (image_mono hi)
  have hins : f '' C ⊆ ⋃ b ∈ T, B b := by
    rintro _ ⟨z,hz,rfl⟩
    have hzS := connectedComponentIn_subset S x hz
    have hzz : z ∈ closure (⋃ i,G i) := hd z
    rw [closure_iUnion_of_finite] at hzz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hzz
    have hconn := (hc i).isPreconnected.subset_closure (subset_insert z _) (by
      intro w hw
      rcases mem_insert_iff.mp hw with rfl|hw
      · exact hi
      · exact subset_closure hw)
    have hsub : insert z (G i) ⊆ S := by
      intro w hw
      rcases mem_insert_iff.mp hw with rfl|hw
      · exact hzS
      · exact hS (mem_iUnion.mpr ⟨i,hw⟩)
    have hGi : G i ⊆ C := by
      have h := hconn.subset_connectedComponentIn (mem_insert z _) hsub
      rw [← connectedComponentIn_eq hz] at h
      exact (subset_insert z _).trans h
    have hzB : f z ∈ B (sgn i) := by
      rw [← hcl i]
      exact image_closure_subset_closure_image hf (mem_image_of_mem _ hi)
    exact mem_iUnion.mpr ⟨sgn i,mem_iUnion.mpr ⟨⟨i,rfl,hGi⟩,hzB⟩⟩
  by_cases hfalse : false ∈ T <;> by_cases htrue : true ∈ T
  · right; right
    have hbfalse : IsClosed (B false) := by obtain ⟨i,hi,_⟩ := hfalse; rw [←hi]; exact hBclosed i
    have hbtrue : IsClosed (B true) := by obtain ⟨i,hi,_⟩ := htrue; rw [←hi]; exact hBclosed i
    apply Subset.antisymm
    · apply closure_minimal _ (hbfalse.union hbtrue)
      intro y hy
      obtain ⟨b,hb⟩ := mem_iUnion.mp (hins hy)
      obtain ⟨_,hb⟩ := mem_iUnion.mp hb
      cases b
      · exact Or.inl hb
      · exact Or.inr hb
    · exact union_subset (hB false hfalse) (hB true htrue)
  · left
    have hbfalse : IsClosed (B false) := by obtain ⟨i,hi,_⟩ := hfalse; rw [←hi]; exact hBclosed i
    apply Subset.antisymm
    · apply closure_minimal _ hbfalse
      intro y hy
      obtain ⟨b,hb⟩ := mem_iUnion.mp (hins hy)
      obtain ⟨hbT,hb⟩ := mem_iUnion.mp hb
      cases b
      · exact hb
      · exact False.elim (htrue hbT)
    · exact hB false hfalse
  · right;left
    have hbtrue : IsClosed (B true) := by obtain ⟨i,hi,_⟩ := htrue; rw [←hi]; exact hBclosed i
    apply Subset.antisymm
    · apply closure_minimal _ hbtrue
      intro y hy
      obtain ⟨b,hb⟩ := mem_iUnion.mp (hins hy)
      obtain ⟨hbT,hb⟩ := mem_iUnion.mp hb
      cases b
      · exact False.elim (hfalse hbT)
      · exact hb
    · exact hB true htrue
  · obtain ⟨b,hb⟩ := hneT
    cases b
    · exact False.elim (hfalse hb)
    · exact False.elim (htrue hb)

theorem profile_attained {n : ℕ} (δ : Gap) (p : Coeff n) :
    ∃ x ∈ Icc δ.val 1, profile δ p = pointErr p x := by
  have hc : Continuous (pointErr p) := by
    unfold pointErr scalarEvalVec
    fun_prop
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc δ.val 1).Nonempty from ⟨1,δ.property.2.le,le_rfl⟩) hc.continuousOn
  refine ⟨x,hx,le_antisymm ?_ (pointErr_le_profile δ p hx)⟩
  apply csSup_le (profile_nonempty δ p)
  rintro _ ⟨y,hy,rfl⟩
  exact hmax hy
end
end MF01.General
