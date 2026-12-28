module
public import RollingFourier.SupportCount

@[expose] public section
namespace MultiplicationBudget.RollingFourier
noncomputable section

/-- The exact good-frequency relative loss δ/s is n^(-1/5)
for the paper's δ=n^(-9/20), s=n^(-1/4). -/
theorem frequency_relative_loss (n : ℝ) (hn : 0 < n) :
    n^(-9/20:ℝ)/n^(-1/4:ℝ) = n^(-1/5:ℝ) := by
  rw [← Real.rpow_sub hn]
  norm_num

/-- The small-characteristic-frequency contribution is at most n^-12
once n≥256 and the even exponent is at least 96 (the paper uses H=2^16).
This avoids treating the exceptional contribution as a multiplicative
pointwise bound. -/
theorem small_frequency_cost (n : ℝ) (hn : 256 ≤ n) (h : ℕ) (hh : 96 ≤ h) :
    (n^(-1/4:ℝ)+n^(-9/20:ℝ))^h ≤ n^(-12:ℝ) := by
  have hn0 : 0 < n := by linarith
  have hn1 : 1 ≤ n := by linarith
  have hδ : n^(-9/20:ℝ) ≤ n^(-1/4:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hs : 2*n^(-1/4:ℝ) ≤ n^(-1/8:ℝ) := by
    have H : (2:ℝ) ≤ n^(1/8:ℝ) := by
      calc
        _ = (256:ℝ)^(1/8:ℝ) := by
          rw [show (256:ℝ)=(2:ℝ)^8 by norm_num,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
          norm_num
        _ ≤ _ := Real.rpow_le_rpow (by norm_num) hn (by norm_num)
    calc
      _ ≤ n^(1/8:ℝ)*n^(-1/4:ℝ) :=
        mul_le_mul_of_nonneg_right H (by positivity)
      _ = _ := by rw [← Real.rpow_add hn0]; norm_num
  have hbase : n^(-1/4:ℝ)+n^(-9/20:ℝ) ≤ n^(-1/8:ℝ) := by linarith
  calc
    _ ≤ (n^(-1/8:ℝ))^h := pow_le_pow_left₀ (by positivity) hbase _
    _ = n^((-1/8:ℝ)*(h:ℝ)) := by rw [Real.rpow_mul_natCast hn0.le]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by
      have H : (96:ℝ) ≤ h := by exact_mod_cast hh
      linarith)

/-- If the number of actual backwards replacements is ≤n^4/2, the
combined small and exceptional frequency error is ≤n^-8 before the
common multiplicative product. -/
theorem total_frequency_error (n : ℝ) (hn : 0 < n) (m : ℕ)
    (hm : (m:ℝ) ≤ n^4/2) :
    (m:ℝ)*(2*n^(-12:ℝ)) ≤ n^(-8:ℝ) := by
  calc
    _ ≤ (n^4/2)*(2*n^(-12:ℝ)) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = n^(-8:ℝ) := by
      have hp : n^4 = n^(4:ℝ) := by norm_num
      rw [hp]
      calc
        _ = n^(4:ℝ)*n^(-12:ℝ) := by ring
        _ = _ := by rw [← Real.rpow_add hn]; norm_num

end
end MultiplicationBudget.RollingFourier
