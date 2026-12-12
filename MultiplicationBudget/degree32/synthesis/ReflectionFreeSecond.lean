import Mathlib.Tactic

namespace MF25.ReflectionFreeSecond

variable {K : Type*} [Field K] [CharZero K]

theorem quartic (r p j : K) (hp : p = 2 * r ^ 2 - 4 * r / 3)
    (hj : j = p + 2 * r + 10 / 3)
    (he : p * j = (-2 / 3) * (4 * r ^ 2 + 2 * j - p + 8 * r / 3)) :
    9 * r ^ 4 - 3 * r ^ 3 + 22 * r ^ 2 - 2 * r + 10 = 0 := by
  rw [hj, hp] at he
  linear_combination 9 * he / 4

theorem nonvanishing (E V : K) (h₁ : 3 * E / 4 - V = 1)
    (h₂ : -17 / 4 + 29 * E / 24 + 17 * V / 36 = 0) : E ≠ 6 ∧ V ≠ 0 := by
  have hE : E = 136 / 45 := by
    linear_combination (17 * h₁ / 36 + h₂) * 16 / 25
  have hV : V = 19 / 15 := by linear_combination 3 * hE / 4 - h₁
  rw [hE, hV]
  norm_num

#print axioms quartic
#print axioms nonvanishing

end MF25.ReflectionFreeSecond
