module

public import StructureCompetition.IsolatedGaps.ScalarRoot

/-! A common quadratic controls every repeated root of the three magnitude tests. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

def derivative53 (v w α μ wgt s : ℝ) := -α*v-2*μ*s*w-53*wgt*s^52

lemma defect_derivative (u v w α μ wgt s : ℝ) :
    HasDerivAt (defect u v w α μ wgt) (derivative53 v w α μ wgt s) s := by
  unfold defect nominal derivative53
  convert (((hasDerivAt_const s u).sub (((hasDerivAt_id' s).const_mul α).mul_const v)).sub
    ((((hasDerivAt_id' s).pow 2).const_mul μ).mul_const w)).sub
    (((hasDerivAt_id' s).pow 53).const_mul wgt) using 1
  norm_num
  ring

variable {u v w α μ ν s r t x y a b c : ℝ}

lemma repeated_test (he : defect u v w α μ r t = 0) (hd : derivative53 v w α μ r t = 0) :
    53*u + (-52*α*v)*t + (-51*μ*w)*t^2 = 0 := by
  unfold defect nominal at he
  unfold derivative53 at hd
  linear_combination 53*he - t*hd

lemma quadratic_secant (h : x ≠ y) (hx : a+b*x+c*x^2 = 0) (hy : a+b*y+c*y^2 = 0) :
    b+c*(x+y) = 0 := by
  have he : (x-y)*(b+c*(x+y)) = 0 := by linear_combination hx-hy
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h)

lemma quadratic_three (hx : a+b*x+c*x^2 = 0) (hy : a+b*y+c*y^2 = 0)
    (ht : a+b*t+c*t^2 = 0) (h₁ : x ≠ y) (h₂ : x ≠ t) (h₃ : y ≠ t) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h := quadratic_secant h₁ hx hy
  have g := quadratic_secant h₂ hx ht
  have he : c*(y-t) = 0 := by linear_combination h-g
  have hc := (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr h₃)
  rw [hc,zero_mul,add_zero] at h
  simp only [hc,h,zero_mul,add_zero] at hx
  exact ⟨hx,h,hc⟩

lemma distinct_root (hv : Signed ν) (hs : 0 < s) (hk : a ≠ b)
    (ha : defect u v w α μ (ν*a) s = 0) (hb : defect u v w α μ (ν*b) t = 0) :
    s ≠ t := by
  rintro rfl
  unfold defect at ha hb
  exact hk (mul_left_cancel₀ hv.ne_zero (mul_right_cancel₀ (pow_ne_zero 53 hs.ne')
    ((sub_eq_zero.mp ha).symm.trans (sub_eq_zero.mp hb))))

end

end StructureCompetition.IsolatedGaps
