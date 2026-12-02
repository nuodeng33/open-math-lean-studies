import Mathlib.Tactic

/-! Algebraic obstructions obtained from the first odd remainders. -/
namespace MF25.HighHeadAxes
variable {K : Type*} [Field K] [CharZero K]

theorem odd_fifth_column (a b c : K) (h₄ : 3*a^2=0) (h₂ : 3*b^2+6*a*c=0) :
    a=0 ∧ b=0 := by
  have h : a=0 := by
    rcases mul_eq_zero.mp h₄ with h | h
    · norm_num at h
    · exact pow_eq_zero h
  subst a
  simp only [mul_zero, zero_mul, add_zero] at h₂
  rcases mul_eq_zero.mp h₂ with h | h
  · norm_num at h
  · exact ⟨rfl,pow_eq_zero h⟩

theorem odd_linear_column (a b c : K) (h₁ : a*(a^2-4*c)=0)
    (h₂ : 3*b^2=0) (h₄ : 3*a^2-2*c=0) : a=0 ∧ b=0 := by
  have h : a^3=0 := by
    linear_combination (-1/5 : K)*h₁ + (2*a/5)*h₄
  have hb : b^2=0 := (mul_eq_zero.mp h₂).resolve_left (by norm_num)
  exact ⟨pow_eq_zero h,pow_eq_zero hb⟩

omit [CharZero K] in
/-- The high-coordinate invariant, with all scalar denominators removed. -/
theorem completed_quadratic (h n s q t₆ t₅ w₀ : K)
    (hh : 12*h*q^2 = -24*w₀-8*t₆*t₅+12*n*s+9*h*s^2) :
    (3*h*s+2*n)^2-3*(2*h*q)^2=8*h*t₆*t₅+4*n^2+24*h*w₀ := by
  linear_combination -h*hh

#print axioms odd_fifth_column
#print axioms odd_linear_column
#print axioms completed_quadratic
end MF25.HighHeadAxes
