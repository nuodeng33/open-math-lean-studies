module

public import LogRank.BrookBase
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A continuous spectral cutoff with a fixed endpoint. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Real
variable {t T : ℝ}

def wave (i : ℕ) (t : ℝ) := (16:ℝ)^(2*i) * exp (-2*t)

def W (T : ℝ) (i : ℕ) (t : ℝ) := (1 + wave i T) / (1 + wave i t)

def b (i : ℕ) (t : ℝ) := 2 - 2 / (1 + wave i t)

theorem wave_pos (i : ℕ) (t : ℝ) : 0 < wave i t := by
  unfold wave
  positivity

theorem wave_antitone (i : ℕ) : Antitone (wave i) := by
  intro t T h
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [h])) (by positivity)

theorem hasDerivAt_wave (i : ℕ) (t : ℝ) :
    HasDerivAt (wave i) (-2 * wave i t) t := by
  unfold wave
  exact ((((hasDerivAt_id' t).const_mul (-2)).exp).const_mul ((16:ℝ)^(2*i))).congr_deriv
    (by ring)

theorem W_pos (T : ℝ) (i : ℕ) (t : ℝ) : 0 < W T i t :=
  div_pos (by have := wave_pos i T; positivity) (by have := wave_pos i t; positivity)

theorem W_end (T : ℝ) (i : ℕ) : W T i T = 1 :=
  div_self (by have := wave_pos i T; positivity)

theorem W_le_one (i : ℕ) (ht : t ≤ T) : W T i t ≤ 1 := by
  rw [W,div_le_one (by have := wave_pos i t; positivity)]
  exact add_le_add_right (wave_antitone i ht) _

theorem b_eq (i : ℕ) (t : ℝ) : b i t = 2 * wave i t / (1 + wave i t) := by
  have := wave_pos i t
  rw [b]
  field_simp
  ring

theorem b_pos (i : ℕ) (t : ℝ) : 0 < b i t := by
  rw [b_eq]
  have := wave_pos i t
  positivity

theorem b_le (i : ℕ) (t : ℝ) : b i t ≤ 2 :=
  sub_le_self _ (by have := wave_pos i t; positivity)

theorem W_loss (T : ℝ) (i : ℕ) (t : ℝ) :
    2 * (1 - W T i t) ≤ b i t := by
  have ht := wave_pos i t
  have hT := wave_pos i T
  rw [W,b_eq]
  field_simp
  linarith only [hT]

theorem hasDerivAt_W (T : ℝ) (i : ℕ) (t : ℝ) :
    HasDerivAt (W T i) (b i t * W T i t) t := by
  have hp := wave_pos i t
  have hn : 1 + wave i t ≠ 0 := by positivity
  apply ((hasDerivAt_const t (1 + wave i T)).fun_div
    ((hasDerivAt_wave i t).const_add 1) hn).congr_deriv
  rw [W,b_eq]
  field_simp
  ring

theorem hasDerivAt_b (i : ℕ) (t : ℝ) :
    HasDerivAt (b i) (b i t * (b i t - 2)) t := by
  have hp := wave_pos i t
  have hn : 1 + wave i t ≠ 0 := by positivity
  apply (((hasDerivAt_const t (2:ℝ)).fun_div
    ((hasDerivAt_wave i t).const_add 1) hn).const_sub 2).congr_deriv
  rw [b_eq]
  field_simp
  ring

theorem b_gamma (i : ℕ) (t : ℝ) :
    1 ≤ b i t - (1/2:ℝ) * deriv (b i) t / b i t := by
  have hp := b_pos i t
  rw [(hasDerivAt_b i t).deriv,mul_left_comm,mul_div_cancel_left₀ _ hp.ne']
  linarith only [hp]

end LogRank.Square.Fast.Brook
