import Mathlib.Tactic.LinearCombination

namespace MF25.ALinearLarge

variable {K : Type*} [Field K] [CharZero K]

/-- Rows 1, 2, 4 and 5 already suffice. At either numerical root of row 4,
row 5 reduces to P. In the remaining branch row 1 first forces Z = 0. -/
theorem finite_zero {x Z Q P : K}
    (e₁ : 2*P*x - P + 8*Q*x - 4*Q - 6*Z = 0)
    (e₂ : 16*P*x - 5*P - 12*Q - 16*Z*x - 20*Z = 0)
    (_e₃ : 8*P*x^2 + 4*P*x - P + 32*Q*x^2 - 32*Q*x + 4*Q +
      16*Z*x^2 - 16*Z*x + 2*Z = 0)
    (e₄ : x*(P+4*Q)*(4*x-1) = 0)
    (e₅ : 8*P*x^2 - 2*P*x + P + 32*Q*x^2 - 8*Q*x + 64*Z*x^2 - 16*Z*x = 0) :
    P = 0 ∧ Q = 0 ∧ Z = 0 := by
  rcases mul_eq_zero.mp e₄ with h | h
  · rcases mul_eq_zero.mp h with hx | hs
    · subst x
      refine ⟨?_, ?_, ?_⟩
      · linear_combination e₅
      · linear_combination (-10*e₁ + 3*e₂ + 5*e₅)/4
      · linear_combination (3*e₁ - e₂ - 2*e₅)/2
    · have hz : Z = 0 := by linear_combination ((2*x-1)*hs - e₁)/6
      have hp : P = 0 := by
        linear_combination e₅ - (8*x^2 - 2*x)*hs - (64*x^2 - 16*x)*hz
      exact ⟨hp, by linear_combination (hs - hp)/4, hz⟩
  · have hx : x = 1/4 := by linear_combination h/4
    rw [hx] at e₁ e₂ e₅
    refine ⟨?_, ?_, ?_⟩
    · linear_combination e₅
    · linear_combination (4*e₁ - e₂ + e₅)/4
    · linear_combination (-6*e₁ + e₂ - 2*e₅)/12

theorem infinity_zero {Z Q P B : K} (hp : 2*P = 0) (hq : 2*Q = 0) (hz : 4*Z = 0)
    (hb : 9*Z + 9*Q - 9*P/4 - 6*B = 0) : P = 0 ∧ Q = 0 ∧ Z = 0 ∧ B = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination hp/2
  · linear_combination hq/2
  · linear_combination hz/4
  · linear_combination (18*hz + 36*hq - 9*hp - 8*hb)/48

#print axioms finite_zero
#print axioms infinity_zero

end MF25.ALinearLarge
