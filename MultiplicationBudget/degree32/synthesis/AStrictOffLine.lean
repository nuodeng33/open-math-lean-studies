import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace MF25.AStrictOffLine

theorem orientation (U S τ R t B Δ v : ℝ) (hu : 0 < U) (hr : 0 < R)
    (hv : v < 0) (hb : Δ*B < 0) (hp : 0 < t*τ/S) :
    (2*U*Δ*(-12*v))/(R^6*S^3*U^9*t^23/(2*B^3*τ^7)) < 0 := by
  have hB := right_ne_zero_of_mul hb.ne
  have hS : S ≠ 0 := by intro h; simp [h] at hp
  have ht : t ≠ 0 := by intro h; simp [h] at hp
  have hτ : τ ≠ 0 := by intro h; simp [h] at hp
  have hpos : 0 < B^2*τ^6/(R^6*S^2*U^8*t^24) := by positivity
  have he : (2*U*Δ*(-12*v))/(R^6*S^3*U^9*t^23/(2*B^3*τ^7)) =
      (-48*v)*(Δ*B)*(t*τ/S)*(B^2*τ^6/(R^6*S^2*U^8*t^24)) := by
    field_simp
    ring
  rw [he]
  have hv' : 0 < -48*v := mul_pos_of_neg_of_neg (by norm_num) hv
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hv' hb) hp) hpos

theorem slope (l s a : ℝ) (hs : s ≠ 0)
    (h₁ : 2*l^2 - 15*l*s + 9*s^2/2 - 4*a = 0)
    (h₂ : 24*l^2 + 12*l*s - 5*s^2 - 16*a = 0) :
    16*(l/s)^2 + 72*(l/s) - 23 = 0 := by
  field_simp
  linear_combination h₂ - 4*h₁

theorem count : (23816 : ℕ) + 2*(2*16 + 31*6) = 24252 := by decide

#print axioms orientation
#print axioms slope
#print axioms count

end MF25.AStrictOffLine
