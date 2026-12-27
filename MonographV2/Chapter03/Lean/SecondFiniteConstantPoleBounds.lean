import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic

namespace MultiplicationBudget.BReflection.Semilinear
noncomputable section
set_option maxHeartbeats 600000
variable {K Γ:Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

private theorem constantPole_div_bound (V:Valuation K Γ) {c z:K} {D:Γ}
    (hc:1<V c) (h:V (c*z)≤D):V z≤D*V c⁻¹:=by
  have hc0:c≠0:=by rintro rfl;simp at hc
  calc
    V z=V (c*z)*V c⁻¹:=by
      rw [←map_mul]
      congr 1
      field_simp [hc0]
    _≤D*V c⁻¹:=mul_le_mul_of_nonneg_right h zero_le

/-- The exact original three c-slopes give simultaneously e=x*h,
s,r of order delta=1/c relative to their respective true direction
scales. A≤1 is essential to bound V6*e in the first-odd direction.
The inputs are bounds of actual c=0 intercepts, supplied by the
structural four-color monic-division grade. -/
theorem second_finite_constant_pole_bounds (V:Valuation K Γ)
    (c e s r v6 R11 R10 R9:K) (A B:Γ) (hA:A≤1) (hc:1<V c)
    (h2:V (2:K)=1) (hv:V v6≤A)
    (h11:V R11≤A*B) (h10:V R10≤A) (h9:V R9≤B)
    (he:c*e=R11) (hs:2*c*s= -R10) (hr:c*(2*r-v6*e)= -R9):
    V e≤A*B*V c⁻¹ ∧ V s≤A*V c⁻¹ ∧ V r≤B*V c⁻¹:=by
  have hE:V e≤A*B*V c⁻¹:=constantPole_div_bound V hc (by rw [he];exact h11)
  have hs':c*(2*s)= -R10:=by linear_combination hs
  have hS:V (2*s)≤A*V c⁻¹:=constantPole_div_bound V hc (by rw [hs',V.map_neg];exact h10)
  rw [map_mul,h2,one_mul] at hS
  have hR:V (2*r-v6*e)≤B*V c⁻¹:=constantPole_div_bound V hc (by rw [hr,V.map_neg];exact h9)
  have haa:A*A≤1:=by
    simpa only [one_mul] using mul_le_mul hA hA zero_le zero_le
  have hVE:V (v6*e)≤B*V c⁻¹:=by
    rw [map_mul]
    calc
      V v6*V e≤A*(A*B*V c⁻¹):=mul_le_mul hv hE zero_le zero_le
      _=(A*A)*(B*V c⁻¹):=by ac_rfl
      _≤1*(B*V c⁻¹):=mul_le_mul_of_nonneg_right haa zero_le
      _=B*V c⁻¹:=one_mul _
  have hsum:=V.map_add_le hR hVE
  have heq:(2*r-v6*e)+v6*e=2*r:=sub_add_cancel _ _
  rw [heq,map_mul,h2,one_mul] at hsum
  exact ⟨hE,hS,hsum⟩

#print axioms second_finite_constant_pole_bounds
end
end MultiplicationBudget.BReflection.Semilinear
