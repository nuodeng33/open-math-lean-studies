import Mathlib.Tactic

namespace MF25.ReflectionOcticDeep

variable {K : Type*} [Field K] [CharZero K]

theorem forced_values (F J v : K) (hf : v*F = 8) (hj : v*J = 48)
    (he : J + 10*F = -64) : v = -2 ∧ F = -4 ∧ J = -24 := by
  have hv : v = -2 := by linear_combination (v * he - hj - 10 * hf) / 64
  rw [hv] at hf hj
  exact ⟨hv, by linear_combination -hf / 2, by linear_combination -hj / 2⟩

theorem deep_exclusion (F J v : K) (hf : v*F = 8) (hj : v*J = 48)
    (he : J + 10*F = -64) (hne : F ≠ -4) : False :=
  hne (forced_values F J v hf hj he).2.1

theorem cubic (F J v x : K) (hf : F = -4) (hj : J = -24)
    (h₁ : -8*x^3 - 40*x^2 - 60*x - 40 + F*v = 0)
    (h₂ : 80*x^3 + 400*x^2 + 600*x + 400 + J*v = 0) :
    x ≠ 0 ∧ 2*x^3 + 10*x^2 + 15*x + 10 = 0 := by
  rw [hf] at h₁
  rw [hj] at h₂
  have hc : 2*x^3 + 10*x^2 + 15*x + 10 = 0 := by
    linear_combination (h₂ - 6 * h₁) / 64
  refine ⟨?_, hc⟩
  intro hx
  rw [hx] at hc
  norm_num at hc

theorem cubic_exclusion (x h : K) (hc : 2*x^3 + 10*x^2 + 15*x + 10 = 0)
    (h₁ : 64 + x*h = 0) (h₂ : 64 - 2*h - 32/3 = 0) : False := by
  have hh : h = 80/3 := by linear_combination -h₂ / 2
  rw [hh] at h₁
  have hx : x = -12/5 := by linear_combination 3 * h₁ / 80
  rw [hx] at hc
  norm_num at hc

theorem constant_exclusion (F J v : K) (hf : F = -4) (hj : J = -24)
    (h₁ : -8 + F*v = 0) (h₂ : 80 + J*v = 0) : False := by
  rw [hf] at h₁
  rw [hj] at h₂
  have h : (128 : K) = 0 := by linear_combination h₂ - 6 * h₁
  norm_num at h

#print axioms forced_values
#print axioms deep_exclusion
#print axioms cubic
#print axioms cubic_exclusion
#print axioms constant_exclusion

end MF25.ReflectionOcticDeep
