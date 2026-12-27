import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic

namespace MultiplicationBudget.BReflection.Semilinear
noncomputable section
set_option maxHeartbeats 500000
variable {K Γ:Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

/-- The actual reciprocal equation follows from the exact degree-two high
row. This is the x-polar estimate in the original finite/constant proofs.
The scale S is any actual nonzero product of the two chosen direction scales.
It needs only the two integral normalized high coefficients, not a bound on x. -/
theorem second_finite_pole_eta (V:Valuation K Γ) (x H h0 h1 S:K)
    (hS:S≠0) (hx:1<V x) (h6:V (6:K)≤1)
    (h0i:V (h0/S)≤1) (h1i:V (h1/S)≤1)
    (he:H*x^2=6*h0+6*x*h1) :
    V (x*H/S)≤1 ∧ V (H/S)<1 ∧ V (x*H/S-6*(h1/S))<1 := by
  have hx0:x≠0:=by rintro rfl; simp at hx
  have hinv:V x⁻¹<1:=by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx
  have hterm:V ((h0/S)*x⁻¹)<1:=by
    rw [map_mul]
    calc
      V (h0/S)*V x⁻¹ ≤ 1*V x⁻¹ := mul_le_mul_of_nonneg_right h0i zero_le
      _<1 := by simpa only [one_mul] using hinv
  have hrec:x*H/S=6*(h1/S+(h0/S)*x⁻¹):=by
    calc
      x*H/S=(H*x^2)/(S*x):=by field_simp [hx0,hS]
      _=6*(h1/S+(h0/S)*x⁻¹):=by rw [he];field_simp [hx0,hS];ring
  have heta:V (x*H/S)≤1:=by
    rw [hrec,map_mul]
    calc
      V (6:K)*V (h1/S+(h0/S)*x⁻¹)≤1*1 :=
        mul_le_mul h6 (V.map_add_le h1i hterm.le) zero_le zero_le
      _=1:=one_mul _
  have hH:H/S=(x*H/S)*x⁻¹:=by field_simp [hx0,hS]
  refine ⟨heta,?_,?_⟩
  · rw [hH,map_mul]
    calc
      V (x*H/S)*V x⁻¹≤1*V x⁻¹:=mul_le_mul_of_nonneg_right heta zero_le
      _<1:=by simpa only [one_mul] using hinv
  · have hdiff:x*H/S-6*(h1/S)=6*((h0/S)*x⁻¹):=by rw [hrec];ring
    rw [hdiff,map_mul]
    calc
      V (6:K)*V ((h0/S)*x⁻¹)≤1*V ((h0/S)*x⁻¹) :=
        mul_le_mul_of_nonneg_right h6 zero_le
      _<1:=by simpa only [one_mul] using hterm

#print axioms second_finite_pole_eta
end
end MultiplicationBudget.BReflection.Semilinear
