import TiltInverseNoRoot

namespace TiltInverse

open LinearMap

def weight (z : ℚ) (n a : ℕ) := (coeff z n a)^2 + (coeff z n (n-a))^2

theorem positive {z : ℚ} (hz : Safe z) {n a : ℕ} (ha : 0 < a) (hb : a < n) :
    0 < weight z n a := by
  have ok := one_weight hz ha (show 0 < n-a by omega)
  rw [Nat.add_sub_of_le hb.le] at ok
  unfold weight
  rcases ok with h|h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)

theorem positive_tilt {q : ℚ} (hp : 0 < q) (ho : q ≠ 1) {n a : ℕ} (ha : 0 < a)
    (hb : a < n) : 0 < weight (-q) n a :=
  positive (good_tilt hp ho) ha hb

end TiltInverse
