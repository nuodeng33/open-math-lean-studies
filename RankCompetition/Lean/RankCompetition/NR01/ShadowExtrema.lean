module

public import RankCompetition.NR01.ShadowFull

/-!
# Extrema on faces of a bounded orthant slice
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

variable {x y : I → ℝ}


/-- A descending step preserves the active face and ends on a smaller face. -/
theorem vertex_min (hW : NoRay W) (hx : Feasible W b x) (f : (I → ℝ) →ₗ[ℝ] ℝ) :
    ∃ v : Points W b, active x ⊆ active v.val ∧ f v.val ≤ f x := by
  let opts := univ.filter fun A : Finset I =>
    ∃ y, Feasible W b y ∧ active x ⊆ active y ∧ f y ≤ f x ∧ A = active y
  have ho : opts.Nonempty := ⟨active x,mem_filter.mpr
    ⟨mem_univ _,x,hx,Subset.refl _,le_rfl,rfl⟩⟩
  obtain ⟨A,ha,hmax⟩ := opts.exists_max_image Finset.card ho
  obtain ⟨y,hy,hxy,hf,rfl⟩ := (mem_filter.mp ha).2
  refine ⟨⟨y,hy,?_⟩,hxy,hf⟩
  intro z hz he
  by_contra hne
  have hdir : ∃ u ∈ W, (∀ i ∈ active y, u i = 0) ∧ u ≠ 0 ∧ f u ≤ 0 := by
    rcases le_total (f z) 0 with h|h
    · exact ⟨z,hz,he,hne,h⟩
    exact ⟨-z,W.neg_mem hz,fun i hi => by simp [he i hi],neg_ne_zero.mpr hne,by simpa⟩
  obtain ⟨u,hu,hu0,hun,hfu⟩ := hdir
  have neg : ∃ i ∈ univ, u i < 0 := by
    by_contra! hh
    exact hun (hW _ hu fun i => hh i (mem_univ _))
  obtain ⟨t,ht,hp,j,_,hj,_,hj'⟩ := step (fun i _ => hy.2 i)
    (fun i _ h => (hu0 i (mem_active.mpr h)).symm.le) neg
  have hv : Feasible W b (y + t • u) := by
    refine ⟨?_,fun i => hp i (mem_univ _)⟩
    rw [add_sub_right_comm]
    exact W.add_mem hy.1 (W.smul_mem t hu)
  have sub : active y ⊆ active (y + t • u) := by
    intro i hi
    simp [mem_active.mp hi,hu0 i hi]
  have ss : active y ⊂ active (y + t • u) := (ssubset_iff_of_subset sub).mpr
    ⟨j,mem_active.mpr hj',fun h => hj.ne' (mem_active.mp h)⟩
  have cmp : f (y+t • u) ≤ f x := by
    rw [map_add,map_smul,smul_eq_mul]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le hfu)).trans hf
  exact (card_lt_card ss).not_ge (hmax _ (mem_filter.mpr
    ⟨mem_univ _,_,hv,hxy.trans sub,cmp,rfl⟩))

theorem vanish_face (hW : NoRay W) (hx : Feasible W b x) (f : (I → ℝ) →ₗ[ℝ] ℝ)
    (he : ∀ v : Points W b, active x ⊆ active v.val → f v.val = 0) : f x = 0 := by
  obtain ⟨v,hv,hmin⟩ := vertex_min hW hx f
  obtain ⟨w,hw,hmax⟩ := vertex_min hW hx (-f)
  rw [he v hv] at hmin
  rw [LinearMap.neg_apply,LinearMap.neg_apply,he w hw,neg_le_neg_iff] at hmax
  exact le_antisymm hmax hmin

theorem positive_step (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, x i = 0 → 0 ≤ y i) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 0 ≤ (x + t • y) i := by
  by_cases h : ∃ i ∈ univ, y i < 0
  · obtain ⟨t,ht,hp,_⟩ := step (fun i _ => hx i) (fun i _ => hy i) h
    exact ⟨t,ht,fun i => hp i (mem_univ _)⟩
  push Not at h
  exact ⟨1,one_pos,fun i => by simpa using add_nonneg (hx i) (h i (mem_univ _))⟩

end RankCompetition.NR01.Odd.Slice
