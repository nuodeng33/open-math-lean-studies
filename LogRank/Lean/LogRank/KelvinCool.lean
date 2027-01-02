module

public import LogRank.KelvinMotion

/-! Cooling loses at most twice the heat times the first derivative load. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Kelvin

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook

variable {I J : Type} [Fintype I] [Fintype J] {d k m n : ℕ}
    {M : Matrix I (I × I) ℝ} {β : I → ℕ} {F G : FieldOf I}
    {r T s t c ε : ℝ}

open Celsius

theorem cool (hf : Within k F) (hk : k ≤ d) (a : I → ℝ) (c : ℝ) :
    sqMean d F - 2*c * load d a F ≤ sqMean d (heat (-c) a F) := by
  rw [single_expand hf hk (Nat.le_succ d),single_mark a hf hk,heat,
    single_tint _ hf hk (Nat.le_succ d),mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [← mul_assoc,← sub_mul,marked,mul_left_comm (2*c),← mul_one_sub,
    gain_exp]
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (fee_nn _)) (sq_nonneg _)
  rw [sq,← Real.exp_add]
  linarith only [Real.add_one_le_exp (-c*charge a p.2 + -c*charge a p.2)]

theorem cool_warm (hf : Within k F) (hk : k ≤ d) (β : I → ℕ) (c t : ℝ) :
    sqMean d (warm β c t F) - 2*c * load d (fun i => g (β i) t) (warm β c t F) ≤
      sqMean d F := by
  have hh := cool (within_warm β c t hf) hk (fun i => g (β i) t) c
  have he : heat (-c) (fun i => g (β i) t) (warm β c t F) = F := by
    rw [warm,heat_add,neg_add_cancel,heat]
    simpa only [zero_mul,Real.exp_zero] using (Celsius.tint_one F)
  rwa [he] at hh

theorem cold_peak {P : ℝ → FieldOf I} (hf : Within k (P t)) (hk : k+k ≤ d)
    (hc : 0 ≤ c) (hl : fourthLoad d β c P t ≤ 10 * fourth d β c P t) :
    (1-20*c)*fourth d β c P t ≤ sqMean d (P t * P t) := by
  have hh : fourth d β c P t - 2*c*fourthLoad d β c P t ≤ sqMean d (P t*P t) :=
    cool_warm (hf.mul hf) hk β c t
  linarith only [hh,mul_le_mul_of_nonneg_left hl hc]

end LogRank.Kelvin
