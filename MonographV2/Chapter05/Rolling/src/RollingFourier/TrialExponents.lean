module
public import RollingFourier.SupportCount

@[expose] public section
namespace MultiplicationBudget.RollingFourier
noncomputable section

/-- Weighted trial failure exponent with the original deviation
K² n^(-1/8) and per-gate bound B=128K. At most n gate trials are used.
Substituting K=n/log₂ n gives n^(3/4)/(32768 log₂² n). -/
theorem weighted_trial_exponent (n K t N : ℝ)
    (hn : 0 < n) (hK : 0 < K) (ht : 0 < t)
    (hN : 0 < N) (hNn : N ≤ n) (hKt : K = n/t) :
    n^(3/4:ℝ)/(32768*t^2) ≤
      ((K^2*n^(-1/8:ℝ))^2)/(2*N*(128*K)^2) := by
  have hmono : ((K^2*n^(-1/8:ℝ))^2)/(2*n*(128*K)^2) ≤
      ((K^2*n^(-1/8:ℝ))^2)/(2*N*(128*K)^2) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    gcongr
  refine le_trans (le_of_eq ?_) hmono
  rw [hKt]
  have hp : (n^(-1/8:ℝ))^2 = n^(-1/4:ℝ) := by
    rw [← Real.rpow_mul_natCast hn.le]
    norm_num
  rw [mul_pow,hp]
  have hp' : n*n^(-1/4:ℝ) = n^(3/4:ℝ) := by
    nth_rw 1 [← Real.rpow_one n]
    rw [← Real.rpow_add hn]
    norm_num
  rw [← hp']
  field_simp
  ring

/-- Rejection count increments are at most one and the original
allowed deviation is W/L³; under T≤n, W≥K=n/t and L≤t, their
Azuma exponent is at least n/(2t^8). -/
theorem rejection_count_exponent (n t K L W T : ℝ)
    (hn : 0 < n) (ht : 0 < t) (hK : 0 < K) (hL : 0 < L)
    (hW : K ≤ W) (hT : 0 < T) (hTn : T ≤ n) (hLt : L ≤ t)
    (hKt : K = n/t) :
    n/(2*t^8) ≤ (W/L^3)^2/(2*T) := by
  have hbase : K/t^3 ≤ W/L^3 := by
    calc
      _ ≤ K/L^3 := div_le_div_of_nonneg_left hK.le (by positivity)
        (pow_le_pow_left₀ hL.le hLt _)
      _ ≤ _ := div_le_div_of_nonneg_right hW (by positivity)
  have H : (K/t^3)^2/(2*n) ≤ (W/L^3)^2/(2*T) := by
    calc
      _ ≤ (W/L^3)^2/(2*n) := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hbase _) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  refine le_trans (le_of_eq ?_) H
  rw [hKt]
  field_simp

end
end MultiplicationBudget.RollingFourier
