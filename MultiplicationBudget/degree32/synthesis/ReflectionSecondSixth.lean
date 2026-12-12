import Mathlib.Tactic

namespace MF25.ReflectionSecondSixth

variable {K : Type*} [Field K] [CharZero K]

theorem quadratic_pair (e w : K)
    (h₁ : 5920*e^2 + 480*e*w + 9*w^2 = 0)
    (h₂ : 9200*e^2 + 1120*e*w + 33*w^2 = 0) : e = 0 ∧ w = 0 := by
  have hprod : e * (469*e + 24*w) = 0 := by
    linear_combination (11 * h₁ - 3 * h₂) / 80
  have he : e = 0 := by
    by_contra hn
    have hl := (mul_eq_zero.mp hprod).resolve_left hn
    have hw : w = -469*e/24 := by linear_combination hl / 24
    rw [hw] at h₁
    apply pow_ne_zero 2 hn
    linear_combination -576 * h₁ / 13311
  rw [he] at h₁
  refine ⟨he, ?_⟩
  by_contra hn
  apply pow_ne_zero 2 hn
  linear_combination h₁ / 9

theorem coefficient_relation (V m i : K) (hv : V = 0) (he : V = m^2/10 - i/4) :
    2*m^2 = 5*i := by
  linear_combination 20 * (hv - he)

omit [CharZero K] in
theorem vanishing_R (C B A1 A2 D1 D2 R : K) (hc : C ≠ 0) (hb : B = 0)
    (h₁ : A1*B - C*D1 = 0) (h₂ : A2*B - C*D2 = 0) (hr : 7*D1 - 30*D2 = R) :
    R = 0 := by
  rw [hb] at h₁ h₂
  apply mul_left_cancel₀ hc
  linear_combination -7 * h₁ + 30 * h₂ - C * hr

#print axioms quadratic_pair
#print axioms coefficient_relation
#print axioms vanishing_R

end MF25.ReflectionSecondSixth
