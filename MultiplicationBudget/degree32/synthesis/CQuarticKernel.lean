import Mathlib.Tactic

namespace MF25.CQuarticKernel

variable {K : Type*} [Field K]

/-- The cross product is a scalar multiple of the given nonzero kernel
vector. This includes the case of dependent rows, with scalar zero. -/
theorem cross_multiple (a b c d e f p q r : K) (hn : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0)
    (h₁ : a*p + b*q + c*r = 0) (h₂ : d*p + e*q + f*r = 0) :
    ∃ t : K, b*f - c*e = t*p ∧ c*d - a*f = t*q ∧ a*e - b*d = t*r := by
  have hpq : (b*f - c*e)*q = (c*d - a*f)*p := by
    linear_combination f*h₁ - c*h₂
  have hpr : (b*f - c*e)*r = (a*e - b*d)*p := by
    linear_combination b*h₂ - e*h₁
  have hqr : (c*d - a*f)*r = (a*e - b*d)*q := by
    linear_combination d*h₁ - a*h₂
  rcases hn with hp | hq | hr
  · refine ⟨(b*f - c*e)/p, (div_mul_cancel₀ _ hp).symm, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, eq_div_iff hp, hpq]
    · rw [div_mul_eq_mul_div, eq_div_iff hp, hpr]
  · refine ⟨(c*d - a*f)/q, ?_, (div_mul_cancel₀ _ hq).symm, ?_⟩
    · rw [div_mul_eq_mul_div, eq_div_iff hq, hpq]
    · rw [div_mul_eq_mul_div, eq_div_iff hq, hqr]
  · refine ⟨(a*e - b*d)/r, ?_, ?_, (div_mul_cancel₀ _ hr).symm⟩
    · rw [div_mul_eq_mul_div, eq_div_iff hr, hpr]
    · rw [div_mul_eq_mul_div, eq_div_iff hr, hqr]

theorem quadratic_relation (a b c d e f p q r : K) (hn : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0)
    (h₁ : a*p + b*q + c*r = 0) (h₂ : d*p + e*q + f*r = 0) (hc : q^2 = 4*p*r) :
    (c*d - a*f)^2 = 4*(b*f - c*e)*(a*e - b*d) := by
  obtain ⟨t, hx, hy, hz⟩ := cross_multiple a b c d e f p q r hn h₁ h₂
  rw [hx, hy, hz]
  linear_combination t^2*hc

theorem determinant_zero (a b c d e f i j k p q r : K) (hn : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0)
    (h₁ : a*p + b*q + c*r = 0) (h₂ : d*p + e*q + f*r = 0)
    (h₃ : i*p + j*q + k*r = 0) :
    i*(b*f - c*e) + j*(c*d - a*f) + k*(a*e - b*d) = 0 := by
  obtain ⟨t, hx, hy, hz⟩ := cross_multiple a b c d e f p q r hn h₁ h₂
  rw [hx, hy, hz]
  linear_combination t*h₃

#print axioms cross_multiple
#print axioms quadratic_relation
#print axioms determinant_zero

end MF25.CQuarticKernel
