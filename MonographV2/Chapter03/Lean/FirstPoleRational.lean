import FirstPoleBase
import FirstPoleValuation

/-! A parameter of norm below one and trivial norms on the constant
field determine the required center on the polynomial ring. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Semilinear Polynomial MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 22000

variable {Ω Γ : Type} [Field Ω] [Algebra PencilField Ω]
  [LinearOrderedCommGroupWithZero Γ] (ν : Valuation Ω Γ)

structure CenteredAtZero : Prop where
  small : ν (parameter Ω) < 1
  unit : ∀ a : L 31, a ≠ 0 → ν (baseMap Ω (C a)) = 1

variable {ν} (h : CenteredAtZero ν)
include h
theorem CenteredAtZero.bound (p : PencilBase) : ν (baseMap Ω p) ≤ 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact ν.map_add_le hp hq
  | monomial i a =>
    rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow]
    by_cases ha : a = 0
    · rw [ha,map_zero,map_zero,map_zero,zero_mul]
      exact zero_le
    rw [h.unit a ha,one_mul]
    exact pow_le_one₀ zero_le h.small.le

theorem CenteredAtZero.divisible (p : PencilBase) :
    ν (baseMap Ω (X * p)) < 1 := by
  rw [map_mul,map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (h.bound p)) h.small

theorem CenteredAtZero.center (p : PencilBase) :
    p ∈ zeroPrime (L 31) ↔ ν (baseMap Ω p) < 1 := by
  rw [zeroPrime, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨f,rfl⟩
    exact h.divisible f
  intro hp
  rw [X_dvd_iff]
  by_contra hn
  have ht := ν.map_sub_lt hp (h.divisible p.divX)
  rw [←map_sub,show p - X*p.divX = C (p.coeff 0) from
    sub_eq_iff_eq_add'.mpr (X_mul_divX_add p).symm,h.unit _ hn] at ht
  exact (lt_irrefl _) ht

#print axioms CenteredAtZero.bound
#print axioms CenteredAtZero.center
end
end MultiplicationBudget.BReflection.GeometricMass
