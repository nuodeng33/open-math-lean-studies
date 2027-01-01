module

public import LogRank.PulseBase

/-! Rank capacity obtained from the square of a real logarithm. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PaneScale

open Real
open scoped Classical
variable {d g K r e a b m : ℕ} {N : ℝ}


def factor (a b : ℕ) : ℝ := 1 / (8 * (a:ℝ)^2 * b)

theorem factor_pos (ha : 0 < a) (hb : 0 < b) : 0 < factor a b := by
  unfold factor
  positivity

theorem size_log (ha : 0 < a) (hg : 2 ≤ g)
    (hn : 1 ≤ N) (hu : N ≤ 2 * (g:ℝ)^a) :
    log N ≤ 2 * a * log g := by
  have ht : 2 ≤ (g:ℝ) := by exact_mod_cast hg
  have hp : 0 < (g:ℝ) := by linarith only [ht]
  have hf := log_le_log (zero_lt_one.trans_le hn) hu
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hf
  have hh : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have h₁ := log_le_log (by norm_num) ht
  have h₂ := mul_le_mul_of_nonneg_right hh (log_nonneg
    (by linarith only [ht] : 1 ≤ (g:ℝ)))
  linarith only [hf,h₁,h₂]

theorem exponent_log (he : 1 ≤ e) (hg : 2 ≤ g) (hu : g < (2^b)^(e+1)) :
    log (g:ℝ) ≤ 2*b*e := by
  have ht : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  have h := log_le_log ht
    (show (g:ℝ) ≤ ((2:ℝ)^b)^(e+1) by exact_mod_cast hu.le)
  rw [Real.log_pow,Real.log_pow,Nat.cast_add,Nat.cast_one] at h
  have h₀ : log 2 ≤ 1 := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h₁ : (e:ℝ)+1 ≤ 2*e := by
    linarith only [show 1 ≤ (e:ℝ) by exact_mod_cast he]
  apply h.trans
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg _)) (by positivity))
  linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg b)]

theorem logarithm_rank (ha : 0 < a) (hb : 0 < b) (he : 1 ≤ e) (hg : 2 ≤ g)
    (hn : 1 ≤ N) (hu : N ≤ 2 * (g:ℝ)^a) (hg' : g < (2^b)^(e+1))
    (hr : log ((r:ℝ)+1) ≤ factor a b * (log N)^2) : r ≤ g^e := by
  have ht : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  have h₁ := size_log ha hg hn hu
  have h₂ : log N ≤ 2*a*(2*b*e) :=
    h₁.trans (mul_le_mul_of_nonneg_left (exponent_log he hg hg') (by positivity))
  have h₃ : log ((r:ℝ)+1) ≤ log ((g:ℝ)^e) := by
    apply hr.trans
    rw [factor,one_div,inv_mul_le_iff₀ (by positivity),Real.log_pow,sq (log N)]
    have hh := mul_le_mul h₁ h₂ (log_nonneg hn) ((log_nonneg hn).trans h₁)
    exact hh.trans_eq (by ring)
  have hl := (Real.log_le_log_iff (by positivity) (by positivity)).mp h₃
  exact_mod_cast (le_trans (le_add_of_nonneg_right zero_le_one) hl)

end LogRank.PaneScale
