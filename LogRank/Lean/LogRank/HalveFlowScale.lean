module

public import LogRank.HalveFlowBase

/-! Arithmetic room for the trace potential and a dyadic singular scale. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.HalveFlow

open Finset Matrix Real Angle Moment
open scoped Classical

variable {K : ℕ}

theorem scale_large (hk : 10^10 ≤ K) : (10^10:ℝ) ≤ K := by exact_mod_cast hk

theorem scale_log (hk : 10^10 ≤ K) : 40000 * log (K:ℝ) ≤ K := by
  have h := scale_large hk
  have hr : 100000 ≤ √(K:ℝ) := (le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hg := log_le_sub_one_of_pos (show 0 < √(K:ℝ) by linarith)
  rw [log_sqrt (by positivity : 0 ≤ (K:ℝ))] at hg
  nlinarith only [hg,hr,sq_sqrt (show 0 ≤ (K:ℝ) by positivity)]

theorem scale_room (hk : 10^10 ≤ K) :
    (K:ℝ)^3000 ≤ 2^(K/4) := by
  have hp : 0 < (K:ℝ) := by linarith only [scale_large hk]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, log_pow]
  have h₂ : (1:ℝ)/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [log_inv] at h
    linarith only [h]
  have h₅ : (K:ℝ) ≤ 5 * ((K/4:ℕ):ℝ) := by
    exact_mod_cast (show K ≤ 5 * (K/4) by omega)
  push_cast
  linarith only [scale_log hk,h₅,mul_le_mul_of_nonneg_left h₂
    (Nat.cast_nonneg (α := ℝ) (K/4))]

theorem price_lower (hk : 10^10 ≤ K) {t f : ℝ} (ht : ((K:ℝ)^1206)⁻¹ < √t)
    (hn : 0 ≤ t) (hf : t^K ≤ f) : -((K:ℝ)^2) ≤ log f := by
  have hp : 0 < (K:ℝ) := by linarith only [scale_large hk]
  have hq := pow_le_pow_left₀ (by positivity) ht.le 2
  rw [sq_sqrt hn] at hq
  have hlog := log_le_log (show 0 < ((((K:ℝ)^1206)⁻¹)^2)^K by positivity)
    ((pow_le_pow_left₀ (by positivity) hq K).trans hf)
  rw [log_pow, log_pow, log_inv, log_pow] at hlog
  push_cast at hlog
  nlinarith only [hlog, mul_le_mul_of_nonneg_left (scale_log hk) hp.le, sq_nonneg (K:ℝ)]

theorem level_exists (hk : 10^10 ≤ K) {t : ℝ} (ht : ((K:ℝ)^1206)⁻¹ < t)
    (hu : t ≤ 1) :
    ∃ l : Fin K, ((2:ℝ)^l.val)⁻¹ ≤ t ∧ t ≤ 2 * ((2:ℝ)^l.val)⁻¹ ∧
        1 ≤ (K:ℝ)^1207 * ((2:ℝ)^l.val)⁻¹ := by
  have hp : 1 ≤ (K:ℝ) := by linarith only [scale_large hk]
  have ht₀ : 0 < t := lt_trans (by positivity) ht
  obtain ⟨j,hj,hu'⟩ := exists_nat_pow_near ((one_le_div ht₀).mpr hu)
    (by norm_num : (1:ℝ) < 2)
  have hj' : (2:ℝ)^j < (K:ℝ)^1206 := lt_of_le_of_lt hj (by
    rw [one_div]
    exact (inv_lt_comm₀ (by positivity) ht₀).mp ht)
  have hbound : j < K/4 := by
    apply lt_of_not_ge
    intro h
    exact hj'.not_ge ((pow_le_pow_right₀ hp (show 1206 ≤ 3000 by decide)).trans
      ((scale_room hk).trans (pow_le_pow_right₀ (by norm_num) h)))
  refine ⟨⟨j+1,by omega⟩,?_,?_,?_⟩
  · change ((2:ℝ)^(j+1))⁻¹ ≤ t
    rw [← one_div, div_le_iff₀ (by positivity), mul_comm]
    exact ((div_lt_iff₀ ht₀).mp hu').le
  · change t ≤ 2 * ((2:ℝ)^(j+1))⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), pow_succ]
    linarith only [(le_div_iff₀ ht₀).mp hj]
  · change 1 ≤ (K:ℝ)^1207 * ((2:ℝ)^(j+1))⁻¹
    rw [← div_eq_mul_inv, one_le_div (by positivity), pow_succ]
    have h₀ : 2 ≤ (K:ℝ) := by linarith only [scale_large hk]
    exact (mul_le_mul hj'.le h₀ (by norm_num) (by positivity)).trans_eq
      (pow_succ (K:ℝ) 1206).symm

end LogRank.HalveFlow
