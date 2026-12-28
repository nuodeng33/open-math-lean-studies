module
public import RollingFourier.SupportCount

@[expose] public section
namespace MultiplicationBudget.RollingFourier
noncomputable section

/-- Exact square-root reciprocal gap used to compare the adjacent
pool size exponents in ROLLING-POOLS §2. -/
theorem inverse_sqrt_gap (j : ℝ) (hj : 1 < j) :
    1/(2*j^(3/2:ℝ)) ≤ 1/Real.sqrt (j-1)-1/Real.sqrt j := by
  have hj0 : 0 < j := zero_lt_one.trans hj
  have hj1 : 0 < j-1 := sub_pos.mpr hj
  have hsj : 0 < Real.sqrt j := Real.sqrt_pos.2 hj0
  have hsold : 0 < Real.sqrt (j-1) := Real.sqrt_pos.2 hj1
  have hle : Real.sqrt (j-1) ≤ Real.sqrt j := Real.sqrt_le_sqrt (by linarith)
  have hden : Real.sqrt (j-1)*Real.sqrt j*(Real.sqrt j+Real.sqrt (j-1)) ≤
      2*j^(3/2:ℝ) := by
    have H := mul_le_mul (mul_le_mul_of_nonneg_right hle hsj.le)
      (by linarith : Real.sqrt j+Real.sqrt (j-1) ≤ 2*Real.sqrt j)
      (by positivity) (by positivity)
    convert H using 1
    rw [← pow_two,Real.sq_sqrt hj0.le]
    have he : j^(3/2:ℝ) = j*Real.sqrt j := by
      rw [Real.sqrt_eq_rpow]
      nth_rw 2 [← Real.rpow_one j]
      rw [← Real.rpow_add hj0]
      norm_num
    rw [he]
    ring
  have hdiff : 1/Real.sqrt (j-1)-1/Real.sqrt j =
      1/(Real.sqrt (j-1)*Real.sqrt j*(Real.sqrt j+Real.sqrt (j-1))) := by
    field_simp
    nlinarith [Real.sq_sqrt hj0.le,Real.sq_sqrt hj1.le]
  rw [hdiff]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden

/-- The two-scale exponent in the nondeficient sampling charge is
uniformly at least u^(2/5)/64. This is the explicit source of the
stretched-exponential summable term in §2, proved by splitting at
j=u^(2/5), not by assuming the asymptotic estimate. -/
theorem window_exponent_lower (u j : ℝ) (hu : 0 < u) (hj : 0 < j) :
    u^(2/5:ℝ)/64 ≤ j/2+u/(64*j^(3/2:ℝ)) := by
  by_cases h : u^(2/5:ℝ) ≤ j
  · have hnon : 0 ≤ u/(64*j^(3/2:ℝ)) := by positivity
    have ht : 0 ≤ u^(2/5:ℝ) := by positivity
    linarith
  · have hjle : j ≤ u^(2/5:ℝ) := le_of_not_ge h
    have hpow : j^(3/2:ℝ) ≤ u^(3/5:ℝ) := by
      calc
        _ ≤ (u^(2/5:ℝ))^(3/2:ℝ) := Real.rpow_le_rpow hj.le hjle (by norm_num)
        _ = _ := by rw [← Real.rpow_mul hu.le]; norm_num
    have H : u^(2/5:ℝ)/64 ≤ u/(64*j^(3/2:ℝ)) := by
      apply (le_div_iff₀ (by positivity : 0 < 64*j^(3/2:ℝ))).2
      calc
        _ = u^(2/5:ℝ)*j^(3/2:ℝ) := by ring
        _ ≤ u^(2/5:ℝ)*u^(3/5:ℝ) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = u := by rw [← Real.rpow_add hu]; norm_num
    linarith

end
end MultiplicationBudget.RollingFourier
