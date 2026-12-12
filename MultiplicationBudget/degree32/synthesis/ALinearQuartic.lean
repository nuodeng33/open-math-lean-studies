import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace MF25.ALinearQuartic

variable {K : Type*} [Field K] [CharZero K]

theorem common_root {X : K} (hx : X ≠ 0)
    (hf : X^2*(X+2)^4*(3*X+4) = 0)
    (hg : (X+2)*(2*X^3 + 5*X^2 - 6) = 0) : X = -2 := by
  by_contra hn
  have h₂ : X+2 ≠ 0 := fun h => hn (by linear_combination h)
  have h₃ := (mul_eq_zero.mp hf).resolve_left
    (mul_ne_zero (pow_ne_zero 2 hx) (pow_ne_zero 4 h₂))
  have he : X = -4/3 := by linear_combination h₃/3
  rw [he] at hg
  norm_num at hg

theorem linear_zero {e p h : K} (hh : h = p)
    (hf : -9*e + 15*p/4 - 3*h/4 = 0)
    (hg : -8*e + 4*p - 4*h = 0) : e = 0 ∧ p = 0 ∧ h = 0 := by
  subst h
  have he : e = 0 := by linear_combination -hg/8
  have hp : p = 0 := by linear_combination hf/3 + 3*he
  exact ⟨he, hp, hp⟩

theorem order_obstruction {n k t j : ℤ} (hk : Odd k)
    (he : k + 8*n = j+t) (hf : 17*n = j + (n-t)) : False := by
  obtain ⟨l, hl⟩ := hk
  omega

theorem order_gap {j t h n : ℤ} (_hj : 0 ≤ j) (ht : 0 < t) (hn : 0 < n)
    (he : j+h = 17*n + 3*t) : j+h > 9*n + t := by
  omega

#print axioms common_root
#print axioms linear_zero
#print axioms order_obstruction
#print axioms order_gap

end MF25.ALinearQuartic
