import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace MF25.ACubicEnds

/-- The sign equivalences also hold at m = 0. -/
theorem cubic_signs {m s D Q : ℝ} (hs : s ≠ 0) (hq : Q ≠ 0)
    (hd : D = 2*m*Q*s^2) :
    (0 < D*Q ↔ 0 < m) ∧ (0 < D ↔ 0 < m*Q) := by
  have hp : 0 < 2*s^2 := mul_pos zero_lt_two (sq_pos_of_ne_zero hs)
  constructor
  · have he : D*Q = m*(2*s^2*Q^2) := by rw [hd]; ring
    rw [he, mul_pos_iff_of_pos_right (mul_pos hp (sq_pos_of_ne_zero hq))]
  · have he : D = m*Q*(2*s^2) := by rw [hd]; ring
    rw [he, mul_pos_iff_of_pos_right hp]

theorem index_gap {A B L M I H K : ℤ}
    (ha : 2*A = 1-L-M) (hb : 2*B = 1-L+M)
    (hh : I = A+H) (hk : I = B+K) :
    H-K = M ∧ |H| + |K| ≥ |M| := by
  have he : H-K = M := by omega
  exact ⟨he, he ▸ abs_sub H K⟩

theorem counts : (2 : ℕ)*56 = 112 ∧ (5 : ℕ)*11 - 9 = 46 := by norm_num

#print axioms cubic_signs
#print axioms index_gap
#print axioms counts

end MF25.ACubicEnds
