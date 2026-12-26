module
public import RollingFourier.SupportCount
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Filter Asymptotics
open scoped Topology
noncomputable section

/-- Exponential domination of every polynomial at positive fractional
power, used to turn the finite iid bounds into uniform failure estimates
over a polynomial number of candidate prefixes. -/
theorem rpow_exp_tail_zero (M β c : ℝ) (hβ : 0 < β) (hc : 0 < c) :
    Tendsto (fun n : ℝ => n^M * Real.exp (-c*n^β)) atTop (𝓝 0) := by
  have H := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (M/β) c hc).comp
    (tendsto_rpow_atTop hβ)
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
  change (n^β)^(M/β)*Real.exp (-c*n^β) = _
  rw [← Real.rpow_mul hn.le]
  have h : β*(M/β) = M := by field_simp
  rw [h]

/-- Failure measure from the original Fourier check (5): since the
prefix has T≥K=n/log₂ n entries, δ=n^(-9/20) and η=n^(-12),
even after multiplying by an arbitrary polynomial factor in n this
probability tends to zero. -/
theorem fourier_check_asymptotic (M : ℝ) :
    Tendsto (fun n : ℝ => n^M * (4*Real.exp (-(n/(Real.log n/Real.log 2))*
      (n^(-9/20:ℝ))^2/8))/(n^(-12:ℝ))) atTop (𝓝 0) := by
  have hlog := (isLittleO_log_rpow_atTop (r := (1/20:ℝ)) (by norm_num)).bound
    (c := Real.log 2) (Real.log_pos (by norm_num))
  have H := (rpow_exp_tail_zero (M+12) (1/20:ℝ) (1/8:ℝ) (by norm_num) (by norm_num)).const_mul 4
  apply squeeze_zero' _ _ (by simpa using H)
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with n hn
    positivity
  · filter_upwards [eventually_gt_atTop (1:ℝ),hlog] with n hn hle
    have hn0 : 0 < n := zero_lt_one.trans hn
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hln : 0 < Real.log n := Real.log_pos hn
    have hlog' : Real.log n/Real.log 2 ≤ n^(1/20:ℝ) := by
      apply (div_le_iff₀ hl2).2
      simpa [Real.norm_eq_abs,abs_of_nonneg hln.le,abs_of_nonneg (Real.rpow_nonneg hn0.le _),mul_comm] using hle
    have hdiv : n^(1/20:ℝ) ≤ n/(Real.log n/Real.log 2)*(n^(-9/20:ℝ))^2 := by
      have hpow : (n^(-9/20:ℝ))^2 = n^(-9/10:ℝ) := by
        rw [← Real.rpow_mul_natCast hn0.le]
        norm_num
      rw [hpow,div_mul_eq_mul_div]
      have hnum : n*n^(-9/10:ℝ) = n^(1/10:ℝ) := by
        nth_rw 1 [← Real.rpow_one n]
        rw [← Real.rpow_add hn0]
        norm_num
      rw [hnum]
      apply (le_div_iff₀ (div_pos hln hl2)).2
      calc
        _ ≤ n^(1/20:ℝ)*n^(1/20:ℝ) := mul_le_mul_of_nonneg_left hlog' (by positivity)
        _ = n^(1/10:ℝ) := by rw [← Real.rpow_add hn0]; norm_num
    have hE : Real.exp (-(n/(Real.log n/Real.log 2))*(n^(-9/20:ℝ))^2/8) ≤
        Real.exp (-(1/8:ℝ)*n^(1/20:ℝ)) := by
      apply Real.exp_le_exp.2
      linarith
    rw [Real.rpow_neg hn0.le,div_inv_eq_mul]
    calc
      _ ≤ (n^M*(4*Real.exp (-(1/8:ℝ)*n^(1/20:ℝ))))*n^(12:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hE (by norm_num)) (by positivity)) (by positivity)
      _ = _ := by rw [Real.rpow_add hn0]; ring

end
end MultiplicationBudget.RollingFourier
