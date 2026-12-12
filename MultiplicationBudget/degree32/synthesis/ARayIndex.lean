import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace MF25.ARayIndex

/-- Compare signs by multiplying by positive squares, without fixing
the sign of the denominator. -/
theorem ray_sign {B D δ l s Q R₆ t K : ℝ}
    (hq : Q ≠ 0) (hr : R₆ ≠ 0) (hd : D = 2*s)
    (hb : B = 2*(2*l+δ)*s) (ht : t = s*Q/R₆) (hk : K = t*Q) :
    B - (2*l+δ)*D = 0 ∧ (0 < K ↔ 0 < D*R₆) := by
  have he : K*(2*R₆^2) = D*R₆*Q^2 := by
    rw [hk, ht, hd]
    field_simp
  constructor
  · rw [hb, hd]
    ring
  · have hp : 0 < 2*R₆^2 := mul_pos zero_lt_two (sq_pos_of_ne_zero hr)
    rw [← mul_pos_iff_of_pos_right hp, he, mul_pos_iff_of_pos_right (sq_pos_of_ne_zero hq)]

/-- The two exceptional indices are precisely where one count can vanish. -/
theorem count_bounds {p n e l : ℤ} (hs : p+n = 4) (hd : p-n = e-l)
    (_he : e = 1 ∨ e = -1) :
    2*p = 4+e-l ∧ 2*n = 4-e+l ∧ |p| + |n| ≥ 4 ∧
    (l ≠ e+4 → l ≠ e-4 → p ≠ 0 ∧ n ≠ 0) := by
  have hp := le_abs_self p
  have hn := le_abs_self n
  omega

/-- Successive signed jumps on an ordered list telescope to the endpoint change. -/
theorem jump_sum (s : ℕ → ℤ) (N : ℕ) :
    ∑ i ∈ Finset.range N, (s (i+1) - s i) = s N - s 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    omega

#print axioms ray_sign
#print axioms count_bounds
#print axioms jump_sum

end MF25.ARayIndex
