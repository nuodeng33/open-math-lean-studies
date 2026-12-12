import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace MF25.ReflectionWideShift

variable {K : Type*} [Field K] [CharZero K]

theorem first_shift {F U G B : K} (hf : F = -3*U) (hg : G = B*U + 2*B*F)
    (he : 0 = U*(B*F - 2*G)) (hb : B ≠ 0) : U = 0 := by
  have h : 7*B*U^2 = 0 := by
    linear_combination -he + 2*U*hg + 3*B*U*hf
  by_contra hu
  exact mul_ne_zero (mul_ne_zero (by norm_num) hb) (pow_ne_zero 2 hu) h

/-- Clear v, cancel B, and complete the square after normalization by D. -/
theorem square_obstruction {B D v L q : K} (hb : B ≠ 0) (hd : D ≠ 0) (hv : v ≠ 0)
    (hl : L = -B*D) (hq : 3*q = -D)
    (he : 0 = 7*B*v - L + q*(-5*B + L/v)) :
    (21*v/D + 4)^2 = -5 := by
  have hq' : q = -D/3 := by linear_combination hq/3
  rw [hl, hq'] at he
  have hp : 21*v^2 + 8*D*v + D^2 = 0 := by
    apply mul_left_cancel₀ hb
    calc
      _ = 3*v*(7*B*v - -B*D + (-D/3)*(-5*B + -B*D/v)) := by field_simp; ring
      _ = _ := by rw [← he, mul_zero, mul_zero]
  field_simp
  linear_combination 21*hp

theorem exclude_nonsquare {B D v L q : K} (hn : ¬ IsSquare (-5 : K))
    (hb : B ≠ 0) (hd : D ≠ 0) (hv : v ≠ 0) (hl : L = -B*D) (hq : 3*q = -D)
    (he : 0 = 7*B*v - L + q*(-5*B + L/v)) : False := by
  apply hn
  refine ⟨21*v/D + 4, ?_⟩
  rw [← pow_two]
  exact (square_obstruction hb hd hv hl hq he).symm

theorem leading_rows {s r c k l : K} (h11 : 2*s*r = 0)
    (h10 : r^2 + 2*s*c - k*s^2 = 0) (h9 : 2*r*c - l*s^2 = 0)
    (hn : s ≠ 0 ∨ r ≠ 0) : r = 0 ∧ s ≠ 0 ∧ l = 0 := by
  have hs : s ≠ 0 := by
    intro h
    have hr : r ≠ 0 := hn.resolve_left (not_not.mpr h)
    exact pow_ne_zero 2 hr (by simpa [h] using h10)
  have hr := (mul_eq_zero.mp h11).resolve_left (mul_ne_zero (by norm_num) hs)
  have hl : l*s^2 = 0 := by simpa [hr] using h9
  exact ⟨hr, hs, (mul_eq_zero.mp hl).resolve_right (pow_ne_zero 2 hs)⟩

#print axioms first_shift
#print axioms square_obstruction
#print axioms exclude_nonsquare
#print axioms leading_rows

end MF25.ReflectionWideShift
