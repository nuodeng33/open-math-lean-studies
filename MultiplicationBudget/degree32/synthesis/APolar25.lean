import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace MF25.APolar25

/-- Both charts have the same even power of t. The remaining multiplier
is strictly positive, including when v or Δ vanishes. -/
theorem orientation {J c Z A t v Δ μ β C : ℝ}
    (hj : J ≠ 0) (hc : c ≠ 0) (hz : Z ≠ 0) (ha : A ≠ 0) (ht : t ≠ 0)
    (hμ : 0 < μ) (hβ : 0 < β) (hC : C = J*c) :
    0 < (μ*Z*J^3*Δ*v)/(β*C^33*t^102/(A^34*Z^29)) ↔ 0 < c*v*Δ := by
  have hp : 0 < μ*A^34*Z^30/(β*J^30*c^34*t^102) := by positivity
  have he : (μ*Z*J^3*Δ*v)/(β*C^33*t^102/(A^34*Z^29)) =
      (c*v*Δ)*(μ*A^34*Z^30/(β*J^30*c^34*t^102)) := by
    rw [hC]
    field_simp
  rw [he, mul_pos_iff_of_pos_right hp]

/-- On the d = 0 axis a nonzero s cannot satisfy both residual equations. -/
theorem axis_nonzero {s : ℝ} (hs : s ≠ 0)
    (h₁ : s*(2*s-3) = 0) (h₂ : s*(36*s-25) = 0) : False := by
  have h := (mul_eq_zero.mp h₁).resolve_left hs
  have h' := (mul_eq_zero.mp h₂).resolve_left hs
  have h29 : (29 : ℝ) = 0 := by linear_combination h' - 18*h
  norm_num at h29

theorem pole_values {H : ℝ} (hh : H ≠ 0)
    (he : H*(2*H-1)*(2*H+1)*(4*H^2+3) = 0) : 2*H = 1 ∨ 2*H = -1 := by
  have hp : 0 < 4*H^2+3 := by positivity
  have h := (mul_eq_zero.mp he).resolve_right hp.ne'
  rcases mul_eq_zero.mp h with h₁ | h₂
  · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hh))
  · exact Or.inr (eq_neg_of_add_eq_zero_left h₂)

theorem counts : (21776 : ℕ) + 2*2*25*18 = 23576 ∧ (2 : ℕ)*2*5*2 = 40 ∧
    (1 : ℤ) + 1 - 1 + 1 - 1 = 1 := by norm_num

#print axioms orientation
#print axioms axis_nonzero
#print axioms pole_values
#print axioms counts

end MF25.APolar25
