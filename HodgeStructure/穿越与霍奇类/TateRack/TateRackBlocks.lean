import TateRackUniform
import Mathlib.Tactic.LinearCombination

namespace TateRack

open Finset

noncomputable def remain (m : ℕ) (w g : ℝ) (j : ℕ) :=
    w^j * g^(m-j) * m.choose j

variable {m j : ℕ} {w g : ℝ}

theorem total (m : ℕ) (w g : ℝ) :
    ∑ j ∈ range (m+1), remain m w g j = (w+g)^m := by
  rw [add_pow]; rfl

theorem stay_shift (m j : ℕ) (w g : ℝ) :
    (↑(j+1):ℝ)*remain (m+1) w g (j+1) = ↑(m+1)*w*remain m w g j := by
  have hc : ((j:ℝ)+1) * ((m+1).choose (j+1) : ℝ) = ((m:ℝ)+1) * m.choose j := by
    rw [mul_comm]
    exact_mod_cast (Nat.add_one_mul_choose_eq m j).symm
  unfold remain
  rw [Nat.add_sub_add_right, pow_succ]
  push_cast
  linear_combination (w^j*w*g^(m-j))*hc

theorem mean (m : ℕ) (w g : ℝ) :
    (w+g) * ∑ j ∈ range (m+1), j*remain m w g j = m*w*(w+g)^m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [sum_range_succ']
    simp only [stay_shift, Nat.cast_zero, zero_mul, add_zero]
    rw [← mul_sum, total, pow_succ]
    ring

theorem larges (hm : 0 < m) (hw : 0 ≤ w) (hg : 0 < g) (hs : 3*w ≤ g) :
    (w+g)^m ≤ 2 * retained (range (m+1)) (remain m w g) Nat.cast (m/2:ℝ) := by
  rw [← total]
  apply split_half _ _ _ _ (by positivity)
  · intro j _
    unfold remain
    positivity
  · exact fun j _ => Nat.cast_nonneg j
  · rw [total]
    apply le_of_mul_le_mul_left _ (show 0 < w+g by positivity)
    rw [mul_left_comm, mean]
    have h := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ (m:ℝ)*(w+g)^m by positivity)
    linarith only [h]

end TateRack
