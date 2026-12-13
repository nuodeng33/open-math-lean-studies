import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace MF25.ALinearOuter

theorem paired_signs {δ φ : ℤ} (hd : δ = 1 ∨ δ = -1) (hp : φ = 1 ∨ φ = -1) :
    (if 0 < φ then (1 : ℤ) else 0) + (if 0 < φ*δ then -δ else 0) = (1-δ)/2 := by
  rcases hd with rfl | rfl <;> rcases hp with rfl | rfl <;> decide

theorem outer_sign {δ : ℤ} (hd : δ = 1 ∨ δ = -1) :
    -δ + (if δ < 0 then -2 else 0) = -1 := by
  rcases hd with rfl | rfl <;> decide

theorem recover_product {z y : ℝ} (he : 1024*z*y/27 + 3200/9 = 0) :
    z*y = -75/8 := by
  linear_combination 27*he/1024

theorem count : (24252 : ℕ) + 2*(3*4 + 8 + 5 + 2*9) = 24338 := by norm_num

#print axioms paired_signs
#print axioms outer_sign
#print axioms recover_product
#print axioms count

end MF25.ALinearOuter
