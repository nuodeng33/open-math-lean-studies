import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace MultiplicationBudget.BRowBridge
noncomputable section
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

private theorem shrink_product (V : Valuation K Γ) {y z : K} {Z : Γ}
    (hy : V y ≤ 1) (hz : V z ≤ Z) : V (y*z) ≤ Z := by
  rw [map_mul]
  exact (mul_le_mul hy hz zero_le zero_le).trans (one_mul Z).le

/-- The sign of the sum is forced by the equal norms of f and J−5f.
The argument also applies to a nontrivial value group with arbitrary rank. -/
theorem corrected_shift_slope (V : Valuation K Γ) (f b J : K)
    (hf : 0 < V f) (hb : V (b+1) < 1) (hJ : V (J-5*f)=V f)
    (h5 : V (5 : K) ≤ 1) : V (J+5*b*f)=V f := by
  have small : V (5*(b+1)*f) < V (J-5*f) := by
    rw [hJ,map_mul,map_mul]
    calc
      V 5 * V (b+1) * V f ≤ 1 * V (b+1) * V f :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5 zero_le) zero_le
      _ < 1 * 1 * V f := mul_lt_mul_of_pos_right (by simpa using hb) hf
      _ = V f := by rw [one_mul,one_mul]
  rw [show J+5*b*f=J-5*f+5*(b+1)*f by ring,V.map_add_eq_of_lt_left small,hJ]

theorem corrected_shift_bounds (V : Valuation K Γ) (A C f x s J a b r u : K)
    (hf : 0 < V f) (hb : V (b+1) < 1) (hJ : V (J-5*f)=V f)
    (h5 : V (5 : K) ≤ 1) (hx : V x ≤ 1)
    (hA : V A ≤ V f) (hC : V C ≤ V f) (har : V (a*r) ≤ V f)
    (e1 : A+f*u-x*s=0) (e3 : C+J*u+5*x*(a*r+b*s)=0) :
    V u ≤ 1 ∧ V (x*s) ≤ V f := by
  have hb1 : V b ≤ 1 := by
    have h := V.map_sub_le hb.le (map_one V).le
    rwa [add_sub_cancel_right] at h
  have h : (J+5*b*f)*u = -(C+5*(b*A)+5*(x*(a*r))) := by
    linear_combination e3 + 5*b*e1
  have hL : V ((J+5*b*f)*u) ≤ V f := by
    rw [h,V.map_neg]
    exact V.map_add_le (V.map_add_le hC (shrink_product V h5 (shrink_product V hb1 hA)))
      (shrink_product V h5 (shrink_product V hx har))
  rw [map_mul,corrected_shift_slope V f b J hf hb hJ h5] at hL
  have hu : V u ≤ 1 := by
    by_contra! hbad
    exact (not_lt_of_ge hL) (by simpa only [mul_one] using mul_lt_mul_of_pos_left hbad hf)
  refine ⟨hu,?_⟩
  rw [←sub_eq_zero.mp e1,mul_comm f u]
  exact V.map_add_le hA (shrink_product V hu le_rfl)

#print axioms corrected_shift_slope
#print axioms corrected_shift_bounds
end
end MultiplicationBudget.BRowBridge
