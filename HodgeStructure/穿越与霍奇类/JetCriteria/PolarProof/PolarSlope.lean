import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Polar
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem rightSlope (d q : K)
    (nonneg : 0 ≤ q) (h : ∀ t : K, 0 < t → t ≤ 1 → 0 ≤ 2 * t * d + t^2*q) :
    0 ≤ d := by
  by_contra! neg
  have hp : 0 < q - d := sub_pos.mpr (lt_of_lt_of_le neg nonneg)
  have t := h (-d / (q-d)) (div_pos (neg_pos.mpr neg) hp)
    ((div_le_iff₀ hp).mpr (by linarith))
  field_simp at t
  have a := mul_nonneg (sq_nonneg d) nonneg
  have b := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (ne_of_lt neg)) neg
  nlinarith

end Polar
