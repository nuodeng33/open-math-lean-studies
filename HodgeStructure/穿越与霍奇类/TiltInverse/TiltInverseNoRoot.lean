import TiltInversePair
import Mathlib.Algebra.Order.Ring.Abs

namespace TiltInverse

open LinearMap

theorem good_tilt {q : ℚ} (hp : 0 < q) (ho : q ≠ 1) : Safe (-q) := by
  refine ⟨neg_ne_zero.mpr hp.ne',?_⟩
  intro k hk h
  have he := congrArg abs h
  rw [abs_pow,abs_neg,abs_of_pos hp,abs_one] at he
  rcases lt_or_gt_of_ne ho with hl|hg
  · exact (pow_lt_one₀ hp.le hl hk.ne').ne he
  exact (one_lt_pow₀ hg hk.ne').ne' he

theorem q_three : Safe (-3) := good_tilt (by norm_num) (by norm_num)

end TiltInverse
