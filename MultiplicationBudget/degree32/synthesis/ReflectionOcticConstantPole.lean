import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace MF25.ReflectionOcticConstantPole

variable {K : Type*} [Field K] [CharZero K]

/-- For nonzero x the three middle rows annihilate the same two blocks
and the coefficient f. -/
theorem middle_rows {x M f T : K} (hx : x ≠ 0)
    (h₁ : x*M = 0)
    (h₂ : -M*(x^2 + 6*x + 6)/6 + 2*f/3 - (x+2)*T = 0)
    (h₃ : 2*x*M/3 + M - 2*f/3 + 2*T = 0) :
    M = 0 ∧ f = 0 ∧ T = 0 := by
  have hm := (mul_eq_zero.mp h₁).resolve_left hx
  have ht : T = 0 := by
    apply mul_left_cancel₀ hx
    linear_combination -h₂ - h₃ - (x^2 + 2*x)*hm/6
  exact ⟨hm, by linear_combination (3*h₂ + (x^2 + 6*x + 6)*hm/2 + 3*(x+2)*ht)/2, ht⟩

/-- At the normalized constant pole the only possible direction is x = 0. -/
theorem constant_pole {a b f n t x u P Q : K}
    (ht : 20*b = t+1)
    (hu : -8*b*x^3 - 40*b*x^2 - 60*b*x - 40*b + u + 5*x^2/3 + 5*x + 2 = 0)
    (ha : 40*a - 2*f*t - 2*f + 60*b^2*P - P/3 + Q = 0)
    (h₁ : x*(120*a*b+n) = 0)
    (h₂ : -(120*a*b+n)*(x^2 + 6*x + 6)/6 + 2*f/3 - (x+2)*(20*b^3*P+b*Q) = 0)
    (h₃ : 2*x*(120*a*b+n)/3 + 120*a*b + n - 2*f/3 + 40*b^3*P + 2*b*Q = 0)
    (h₄ : 80*a*b*x*t - 120*a*b*x + 240*a*b*t - 600*a*b - 6*a*t + 34*a
      - 6*b*f*t + 34*b*f - 2*f + 2*x*t*n/3 - x*n + 2*t*n - 5*n/3
      + (40*b^3*t - 380*b^3 + 40*b^2 - b)*P + (2*b*t - 9*b + 2/3)*Q = 0)
    (hpq : P*Q = 0)
    (hnz : a ≠ 0 ∨ f ≠ 0 ∨ n ≠ 0 ∨ P ≠ 0 ∨ Q ≠ 0) :
    x = 0 ∧ u = 2*t := by
  have hx : x = 0 := by
    by_contra hx
    obtain ⟨hm, hf, hw⟩ := middle_rows (T := 20*b^3*P+b*Q) hx h₁ h₂
      (by linear_combination h₃)
    subst f
    have hpq0 : P = 0 ∧ Q = 0 := by
      by_cases hb : b = 0
      · subst b
        have ht' : t = -1 := by linear_combination -ht
        have hn : n = 0 := by simpa using hm
        subst t n
        have he : P = Q := by linear_combination 3*h₄ - 3*ha
        subst P
        have hq := (mul_eq_zero.mp hpq).elim id id
        exact ⟨hq, hq⟩
      · rcases mul_eq_zero.mp hpq with hp | hq
        · rw [hp, mul_zero, zero_add] at hw
          exact ⟨hp, (mul_eq_zero.mp hw).resolve_left hb⟩
        · rw [hq, mul_zero, add_zero] at hw
          exact ⟨(mul_eq_zero.mp hw).resolve_left
            (mul_ne_zero (by norm_num) (pow_ne_zero 3 hb)), hq⟩
    obtain ⟨hp, hq⟩ := hpq0
    subst P Q
    have ha' : a = 0 := by linear_combination ha/40
    have hn : n = 0 := by simpa [ha'] using hm
    simp [ha', hn] at hnz
  subst x
  exact ⟨rfl, by linear_combination hu + 2*ht⟩

#print axioms middle_rows
#print axioms constant_pole

end MF25.ReflectionOcticConstantPole
