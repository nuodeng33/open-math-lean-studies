import TateRackCount
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace TateRack
open Nat

variable {q i k : ℕ}

theorem enough (hi : 2 ≤ i) (h : k+i ≤ q)
    (hsize : (k+i)^i ≤ 2 * (q-2-k+1-(i-2))^(i-2)) :
    starts q k ≤ finishes q i k := by
  have hpos : 0 < (k+i).descFactorial i := by
    refine lt_of_lt_of_le ?_ (pow_sub_le_descFactorial _ _)
    exact pow_pos (by omega) _
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    _ ≤ starts q k * (2 * (q-2-k).descFactorial (i-2)) :=
      Nat.mul_le_mul_left _ ((descFactorial_le_pow _ _).trans
        (hsize.trans (Nat.mul_le_mul_left _ (pow_sub_le_descFactorial _ _))))
    _ = _ := by rw [← mul_assoc, Nat.mul_comm (starts q k), standard_form hi h]

theorem half_size (hi : 2 ≤ i) (hu : 2*(k+i) ≤ q)
    (hx : ((k : ℝ)+i)^i ≤ 2 * ((q : ℝ)/2)^(i-2)) :
    starts q k ≤ finishes q i k := by
  apply enough hi (by omega)
  have hb : (q : ℝ)/2 ≤ ↑(q-2-k+1-(i-2)) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast (show q ≤ (q-2-k+1-(i-2))*2 by omega)
  have hw := hx.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) (by norm_num))
  exact_mod_cast hw

theorem pair_full (q : ℕ) : starts q 0 = finishes q 2 0 := by
  simp [starts, finishes]

end TateRack
