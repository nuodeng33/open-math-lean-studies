import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace MF25.ACriticalHankel

/-- Clear the signs of both denominators by multiplying by positive squares. -/
theorem hankel_signs {C D t h u : ℝ} (ht : t ≠ 0) (hu : u ≠ 0)
    (he : D*t*u = -h*C) :
    (0 < -D/u ↔ 0 < t*C*h) ∧ (0 < (-D/u)*(-t^3/u) ↔ 0 < t*D) := by
  have hu2 := sq_pos_of_ne_zero hu
  have ht2 := sq_pos_of_ne_zero ht
  constructor
  · have ha : (-D/u)*(u^2*t^2) = t*C*h := by
      calc
        _ = -(D*t*u)*t := by field_simp
        _ = _ := by rw [he]; ring
    rw [← mul_pos_iff_of_pos_right (mul_pos hu2 ht2), ha]
  · have hb : (-D/u)*(-t^3/u) = (t*D)*(t^2/u^2) := by
      field_simp
    rw [hb, mul_pos_iff_of_pos_right (div_pos ht2 hu2)]

/-- The weighted combination is independent of j. Both bounds hold
even without a lower bound on n. -/
theorem index_bounds {e n j W P : ℤ} (he : e = -1 ∨ e = 1) (hj : j = 0 ∨ j = 1)
    (hw : W = -3-n-e*j) (hp : P = e*(2*j-1)) :
    2*W + P = -6 - 2*n - e ∧ W + P ≤ -2-n ∧ W ≤ -2-n := by
  rcases he with rfl | rfl <;> rcases hj with rfl | rfl <;> omega

#print axioms hankel_signs
#print axioms index_bounds

end MF25.ACriticalHankel
