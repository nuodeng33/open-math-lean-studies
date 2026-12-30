module

public import LogRank.BrookDialLift
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The marker scale has logarithmic derivative at least one everywhere. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Real

theorem b_gamma_eq (i : ℕ) (t : ℝ) :
    b i t - (1/2:ℝ) * deriv (b i) t / b i t = 1 + b i t / 2 := by
  have hp := b_pos i t
  rw [(hasDerivAt_b i t).deriv,mul_left_comm,mul_div_cancel_left₀ _ hp.ne']
  ring

theorem hasDerivAt_sqrt_b (i : ℕ) (t : ℝ) :
    HasDerivAt (fun s => √(b i s)) ((b i t / 2 - 1) * √(b i t)) t := by
  have hp := b_pos i t
  apply ((hasDerivAt_b i t).sqrt hp.ne').congr_deriv
  rw [div_eq_iff (by positivity)]
  nlinarith only [congrArg (fun z => (b i t-2)*z) (Real.sq_sqrt hp.le)]

theorem hasDerivAt_inv_sqrt_b (i : ℕ) (t : ℝ) :
    HasDerivAt (fun s => (√(b i s))⁻¹) ((1 - b i t / 2) * (√(b i t))⁻¹) t := by
  have hp := Real.sqrt_pos.mpr (b_pos i t)
  apply ((hasDerivAt_sqrt_b i t).fun_inv hp.ne').congr_deriv
  field_simp
  ring

theorem hasDerivAt_W_div_sqrt_b (T : ℝ) (i : ℕ) (t : ℝ) :
    HasDerivAt (fun s => W T i s / √(b i s)) ((1 + b i t / 2) * (W T i t / √(b i t))) t := by
  simp only [div_eq_mul_inv]
  apply ((hasDerivAt_W T i t).fun_mul (hasDerivAt_inv_sqrt_b i t)).congr_deriv
  ring

theorem hasDerivAt_W_inv (T : ℝ) (i : ℕ) (t : ℝ) :
    HasDerivAt (fun s => (W T i s)⁻¹) (-(b i t * (W T i t)⁻¹)) t := by
  have hp := W_pos T i t
  apply ((hasDerivAt_W T i t).fun_inv hp.ne').congr_deriv
  field_simp

theorem hasDerivAt_V_inv (i : ℕ) (t : ℝ) :
    HasDerivAt (fun s => (V i s)⁻¹) (-(v i t * (V i t)⁻¹)) t := by
  have hp := V_pos i t
  apply ((hasDerivAt_V i t).fun_inv hp.ne').congr_deriv
  field_simp

theorem W_loss_sq {T t : ℝ} (i : ℕ) (ht : t ≤ T) :
    (1 - W T i t)^2 ≤ b i t / 2 := by
  rw [sq]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr (W_le_one i ht))
    (sub_le_self _ (W_pos T i t).le)).trans (by linarith only [W_loss T i t])

theorem W_loss_div_b {T t : ℝ} (i : ℕ) (ht : t ≤ T) :
    (1 - W T i t)^2 / b i t ≤ 1/2 := by
  rw [div_le_iff₀ (b_pos i t)]
  linarith only [W_loss_sq i ht]

end LogRank.Square.Fast.Brook
