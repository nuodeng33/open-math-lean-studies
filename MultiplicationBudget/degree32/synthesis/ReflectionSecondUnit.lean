import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace MF25.ReflectionSecondUnit

variable {K : Type*} [Field K] [CharZero K] {a b d f g h n v : K}

omit [CharZero K] in
theorem mixed_product (hf : d*f = -4*a) (hg : d*g = -4*b) :
    d*(a*g + b*f) = -8*a*b := by
  linear_combination b*hf + a*hg

/-- Neither d nor a*b needs to be cancelled to obtain the constants. -/
theorem recover_constants (hf : d*f = -4*a) (hg : d*g = -4*b)
    (hh : h + 8*(a*g + b*f) = 0)
    (he : -8*a*b + n/3 + d*(-2*h - 6*(a*g + b*f)) = 0) :
    n = 264*a*b ∧ 120*a*b + n = 384*a*b := by
  have hn : n = 264*a*b := by
    linear_combination 3*he + 6*d*hh - 30*(mixed_product hf hg)
  exact ⟨hn, by linear_combination hn⟩

theorem inconsistent (hf : d*f = -4*a) (hg : d*g = -4*b)
    (hv : v*f = 8*a) (he : 80*a*b + v*3*(a*g + b*f) = 0)
    (hab : a*b ≠ 0) : False := by
  have hn : f ≠ 0 := by
    intro hz
    apply hab
    linear_combination (b*v*hz - b*hv)/8
  have h : v = -2*d := by
    apply mul_right_cancel₀ hn
    linear_combination hv + 2*hf
  rw [h] at he
  apply hab
  linear_combination (he + 6*(mixed_product hf hg))/128

theorem mixed_zero (hab : a*b = 0) (hf : d*f = -4*a) (hg : d*g = -4*b) :
    a*g + b*f = 0 := by
  by_cases hd : d = 0
  · linear_combination (2*f*g*hd - g*hf - f*hg)/(-4)
  · apply mul_left_cancel₀ hd
    linear_combination mixed_product hf hg - 8*hab

#print axioms mixed_product
#print axioms recover_constants
#print axioms inconsistent
#print axioms mixed_zero

end MF25.ReflectionSecondUnit
