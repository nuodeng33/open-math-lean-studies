import PoolBetter

open Matrix Module MeasureTheory Set Finset
namespace TestCost
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Metric
theorem finite_menu {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {T : Set E} (ht : T.Nonempty) {x : E}
    (h : ∀ f : E →L[ℝ] ℝ, f ≠ 0 → ∃ y ∈ T, f y < f x) :
    ∃ U : Finset E, (U : Set E) ⊆ T ∧ x ∈ convexHull ℝ (U : Set E) := by
  classical
  let Y := E →L[ℝ] ℝ
  let A : E → Set Y := fun y => {f | f y < f x}
  have ho (y : E) : IsOpen (A y) :=
    isOpen_lt (ContinuousLinearMap.apply ℝ ℝ y).continuous
      (ContinuousLinearMap.apply ℝ ℝ x).continuous
  have hs : sphere (0:Y) 1 ⊆ ⋃ y : T, A y.val := by
    intro f hf
    have hf' : f ≠ 0 := by
      intro he
      simp [he] at hf
    obtain ⟨y,hy,hl⟩ := h f hf'
    exact Set.mem_iUnion.mpr ⟨⟨y,hy⟩,hl⟩
  obtain ⟨s,hc⟩ := (isCompact_sphere (0:Y) 1).elim_finite_subcover _
    (fun y : T => ho y.val) hs
  obtain ⟨t,ht⟩ := ht
  let U := insert t (s.image Subtype.val)
  have hu : (U : Set E) ⊆ T := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hg
    · exact ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
    exact i.property
  refine ⟨U,hu,?_⟩
  by_contra hn
  obtain ⟨f,c,h1,h2⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
     ((Finset.finite_toSet U).isCompact_convexHull ℝ).isClosed hn
  have hnz : f ≠ 0 := by
    have ht' : f x < f t :=
      h1.trans (h2 t (subset_convexHull ℝ _ (Finset.mem_insert_self t _)))
    intro e
    simp [e] at ht'
  have hp := norm_pos_iff.mpr hnz
  have hb : ‖f‖⁻¹ • f ∈ sphere (0:Y) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hc hb)
  obtain ⟨hy',hl⟩ := Set.mem_iUnion.mp hy
  have ht' : y.val ∈ U :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val hy')
  have hlt := h1.trans (h2 y.val (subset_convexHull ℝ _ ht'))
  exact (mul_lt_mul_of_pos_left hlt (inv_pos.mpr hp)).not_gt hl

end
end TestCost
