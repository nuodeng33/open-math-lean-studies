module

public import StructureCompetition.IsolatedGaps.Incidence

/-! Each connected component outside a union of full lines in the real plane is convex. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module Set
open scoped Polynomial
noncomputable section

def side (v z x : Plane) := (x.1-z.1)*v.2 - (x.2-z.2)*v.1

lemma side_zero {v z x : Plane} (hv : v ≠ 0) (h : side v z x = 0) :
    ∃ r : ℝ, z+r • v = x := by
  unfold side at h
  by_cases ha : v.1 = 0
  · have hb : v.2 ≠ 0 := fun he => hv (Prod.ext ha he)
    rw [ha,mul_zero,sub_zero] at h
    have hx := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hb)
    refine ⟨(x.2-z.2)/v.2,Prod.ext ?_ ?_⟩ <;>
      simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,ha,mul_zero,
        add_zero,hx,div_mul_cancel₀ _ hb,add_sub_cancel]
  refine ⟨(x.1-z.1)/v.1,Prod.ext ?_ ?_⟩
  · change z.1+(x.1-z.1)/v.1*v.1 = x.1
    rw [div_mul_cancel₀ _ ha,add_sub_cancel]
  change z.2+(x.1-z.1)/v.1*v.2 = x.2
  field_simp
  linear_combination h

lemma side_mix {a b : ℝ} (hs : a+b = 1) (v x y : Plane) :
    let z := a • x+b • y
    a*side v z x + b*side v z y = 0 := by
  dsimp only [side,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination ((a*x.2+b*y.2)*v.1-(a*x.1+b*y.1)*v.2)*hs

lemma opposite_sides {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b = 1)
    (he : a*u+b*v = 0) : (u ≤ 0 ∧ 0 ≤ v) ∨ (v ≤ 0 ∧ 0 ≤ u) := by
  rcases lt_trichotomy u 0 with h₁|h₁|h₁
  · left
    refine ⟨h₁.le,?_⟩
    by_contra! h₂
    rcases ha.eq_or_lt with h|h
    · rw [← h,zero_add] at hs
      rw [← h,zero_mul,zero_add,hs,one_mul] at he
      exact h₂.ne he
    exact (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h h₁)
      (mul_nonpos_of_nonneg_of_nonpos hb h₂.le)).ne he
  · rw [h₁]
    exact (le_total 0 v).imp (fun h => ⟨le_rfl,h⟩) (fun h => ⟨h,le_rfl⟩)
  right
  refine ⟨?_,h₁.le⟩
  by_contra! h₂
  rcases ha.eq_or_lt with h|h
  · rw [← h,zero_add] at hs
    rw [← h,zero_mul,zero_add,hs,one_mul] at he
    exact h₂.ne' he
  exact (add_pos_of_pos_of_nonneg (mul_pos h h₁) (mul_nonneg hb h₂.le)).ne' he

end

end StructureCompetition.IsolatedGaps
