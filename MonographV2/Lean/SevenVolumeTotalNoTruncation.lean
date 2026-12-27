import SevenVolumeTotalSplit
namespace ChapterSixVolume
attribute [local irreducible] losses contribution sum24
/-- For every actual t-cell, the verified positive loss shows the natural
subtraction in the original arithmetic has not truncated a negative loss. -/
theorem actual_loss_pos (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 24) : 0 < losses n := by
  interval_cases n
  · rw [loss_exact_01]; decide +kernel
  · rw [loss_exact_02]; decide +kernel
  · rw [loss_exact_03]; decide +kernel
  · rw [loss_exact_04]; decide +kernel
  · rw [loss_exact_05]; decide +kernel
  · rw [loss_exact_06]; decide +kernel
  · rw [loss_exact_07]; decide +kernel
  · rw [loss_exact_08]; decide +kernel
  · rw [loss_exact_09]; decide +kernel
  · rw [loss_exact_10]; decide +kernel
  · rw [loss_exact_11]; decide +kernel
  · rw [loss_exact_12]; decide +kernel
  · rw [loss_exact_13]; decide +kernel
  · rw [loss_exact_14]; decide +kernel
  · rw [loss_exact_15]; decide +kernel
  · rw [loss_exact_16]; decide +kernel
  · rw [loss_exact_17]; decide +kernel
  · rw [loss_exact_18]; decide +kernel
  · rw [loss_exact_19]; decide +kernel
  · rw [loss_exact_20]; decide +kernel
  · rw [loss_exact_21]; decide +kernel
  · rw [loss_exact_22]; decide +kernel
  · rw [loss_exact_23]; decide +kernel
  · rw [loss_exact_24]; decide +kernel

theorem actual_natural_loss_no_truncation (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 24) :
    sum24 (contribution n) < 812*24*288*U := by
  have h := actual_loss_pos n hn hn'
  rw [losses_as_sum24] at h
  exact Nat.sub_pos_iff_lt.mp h

theorem actual_real_loss (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 24) :
    (losses n : ℝ) = (812*24*288*U : ℕ) - (sum24 (contribution n) : ℝ) := by
  rw [losses_as_sum24, Nat.cast_sub (actual_natural_loss_no_truncation n hn hn').le]

#print axioms actual_loss_pos
#print axioms actual_natural_loss_no_truncation
#print axioms actual_real_loss
end ChapterSixVolume
