module

public import LogRank.PulseRound

/-! The dimension charge and the regularity scale fit in the common logarithmic loss. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Pulse

open Finset Real Matrix Jet Moment
open scoped Classical
variable {K g d e r t u m : ℕ}

theorem log_size (h : Budget d e g K) {n : ℕ} (hn : n ≤ K^(e+3000)) :
    log ((n:ℝ)+1) ≤ (K:ℝ)^6 := by
  have hk := h.real
  have hk₀ : 1 ≤ (K:ℝ) := by linarith only [hk]
  have hk' := zero_lt_one.trans_le hk₀
  have hn' : (n:ℝ) ≤ (K:ℝ)^(e+3000) := by
    rw [← Nat.cast_pow]
    exact Nat.cast_le.mpr hn
  have h₁ : (n:ℝ)+1 ≤ (K:ℝ)^(e+3000+1) := by
    rw [pow_succ]
    have hp := one_le_pow₀ (n := e+3000) hk₀
    linarith only [hn',hp,mul_le_mul_of_nonneg_left hk (zero_le_one.trans hp)]
  refine (log_le_log (by positivity) h₁).trans ?_
  rw [Real.log_pow]
  have h₂ : ((e+3000+1:ℕ):ℝ) ≤ (K:ℝ)^5 := by
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,pow_succ]
    have he : (e:ℝ) ≤ K := Nat.cast_le.mpr h.exponent
    have hp : (3002:ℝ) ≤ (K:ℝ)^4 :=
      (by norm_num : (3002:ℝ) ≤ 16^4).trans (pow_le_pow_left₀ (by norm_num) hk 4)
    linarith only [hk,he,mul_le_mul_of_nonneg_right hp hk'.le]
  exact (mul_le_mul h₂ (by linarith only [Real.log_le_sub_one_of_pos hk'] : log K ≤ K)
    (log_nonneg hk₀) (by positivity)).trans_eq (pow_succ _ 5).symm

theorem retain_cost (h : Budget d e g K) (ht : 0 < t) (h₁ : t^30 ≤ K)
    (h₂ : t^d ≤ K^3300) {n : ℕ} (hn : n ≤ K^(e+3000)) :
    (t:ℝ)^(4*d+16) * log ((n:ℝ)+1) ≤ (K:ℝ)^27000 := by
  have h₃ : t^16 ≤ K := (Nat.pow_le_pow_right ht (by decide : 16 ≤ 30)).trans h₁
  have h₄ : t^(4*d+16) ≤ K^(3300*4+1) := by
    rw [pow_add,mul_comm 4 d,pow_mul,pow_succ K (3300*4),pow_mul K 3300 4]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left h₂ 4) h₃
  have h₅ : (t:ℝ)^(4*d+16) ≤ (K:ℝ)^(3300*4+1) := by
    rw [← Nat.cast_pow,← Nat.cast_pow]
    exact Nat.cast_le.mpr h₄
  refine (mul_le_mul h₅ (log_size h hn)
    (log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg n))) (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by linarith only [h.real]) (by decide)

end LogRank.Pulse
