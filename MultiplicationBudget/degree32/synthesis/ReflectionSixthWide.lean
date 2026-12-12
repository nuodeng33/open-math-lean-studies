import Mathlib.Tactic

namespace MF25.ReflectionSixthWide

variable {K : Type*} [Field K] [CharZero K]

theorem quadratic_pair (X q : K) (h₁ : 9 * X ^ 2 + 10 * q ^ 2 = 0)
    (h₂ : 18 * X ^ 2 + 6 * X * q + 5 * q ^ 2 = 0) : X = 0 ∧ q = 0 := by
  have hq : q = 0 := by
    by_contra hn
    apply pow_ne_zero 3 hn
    linear_combination (4 * q * h₁ - (6 * X + 15 * q) * (h₂ - 2 * h₁)) / 265
  rw [hq] at h₁
  refine ⟨?_, hq⟩
  by_contra hn
  apply pow_ne_zero 2 hn
  linear_combination h₁ / 9

theorem quartic (X q g p D h : K)
    (hp : p = -(789 * X ^ 3 + 810 * X ^ 2 * q + 6144 * X * g + 1308 * X * q ^ 2 +
      10240 * g * q + 120 * q ^ 3) / 4608)
    (hD : D = g + X ^ 2 / 8 - X * q / 12) (hh : h = 2 * X * q)
    (he : 2 * D * X ^ 2 - 2 * g * h / 3 + h ^ 2 / 216 - p * q = 0) :
    3456 * X ^ 4 + 63 * X ^ 3 * q + 27648 * X ^ 2 * g + 2686 * X ^ 2 * q ^ 2 +
      3924 * X * q ^ 3 + 30720 * g * q ^ 2 + 360 * q ^ 4 = 0 := by
  rw [hp, hD, hh] at he
  linear_combination 13824 * he

theorem zero_q (X q g : K)
    (he : 3456 * X ^ 4 + 63 * X ^ 3 * q + 27648 * X ^ 2 * g + 2686 * X ^ 2 * q ^ 2 +
      3924 * X * q ^ 3 + 30720 * g * q ^ 2 + 360 * q ^ 4 = 0)
    (hq : q = 0) (hn : X ≠ 0) : g = -X ^ 2 / 8 := by
  rw [hq] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  linear_combination he / 27648

#print axioms quadratic_pair
#print axioms quartic
#print axioms zero_q

end MF25.ReflectionSixthWide
