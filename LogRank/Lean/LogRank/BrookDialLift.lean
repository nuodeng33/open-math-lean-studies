module

public import LogRank.BrookDial
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! A second diagonal substitution with bounded inverse and slower variation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Real

def theta : ℝ := 1/128

def slow (i : ℕ) (t : ℝ) := wave i t ^ theta

def V (i : ℕ) (t : ℝ) := (1 + 1 / (1 + slow i t)) / 2

def v (i : ℕ) (t : ℝ) :=
  2 * theta * slow i t / ((1 + slow i t) * (2 + slow i t))

def g (i : ℕ) (t : ℝ) := b i t + v i t

theorem theta_pos : 0 < theta := by norm_num [theta]

theorem slow_pos (i : ℕ) (t : ℝ) : 0 < slow i t :=
  Real.rpow_pos_of_pos (wave_pos _ _) _

theorem hasDerivAt_slow (i : ℕ) (t : ℝ) :
    HasDerivAt (slow i) (-2 * theta * slow i t) t := by
  have hx := wave_pos i t
  apply ((hasDerivAt_wave i t).rpow_const (p := theta) (Or.inl hx.ne')).congr_deriv
  rw [Real.rpow_sub_one hx.ne',slow]
  field_simp

theorem V_lower (i : ℕ) (t : ℝ) : 1/2 ≤ V i t := by
  have := slow_pos i t
  rw [V]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by norm_num)

theorem V_pos (i : ℕ) (t : ℝ) : 0 < V i t :=
  lt_of_lt_of_le (by norm_num) (V_lower _ _)

theorem V_le_one (i : ℕ) (t : ℝ) : V i t ≤ 1 := by
  have h := slow_pos i t
  have hx : 1 / (1 + slow i t) ≤ 1 := (div_le_one (by positivity)).mpr
    (le_add_of_nonneg_right h.le)
  rw [V]
  linarith only [hx]

theorem V_inv_le (i : ℕ) (t : ℝ) : (V i t)⁻¹ ≤ 2 := by
  rw [inv_le_comm₀ (V_pos i t) (by norm_num)]
  simpa only [one_div] using V_lower i t

theorem v_pos (i : ℕ) (t : ℝ) : 0 < v i t := by
  have := slow_pos i t
  have := theta_pos
  unfold v
  positivity

theorem v_le (i : ℕ) (t : ℝ) : v i t ≤ 2 * theta := by
  have hx := slow_pos i t
  rw [v,div_le_iff₀ (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) theta_pos.le)
  nlinarith only [hx,sq_nonneg (slow i t)]

theorem b_le_g (i : ℕ) (t : ℝ) : b i t ≤ g i t :=
  le_add_of_nonneg_right (v_pos _ _).le

theorem g_pos (i : ℕ) (t : ℝ) : 0 < g i t := (b_pos i t).trans_le (b_le_g i t)

theorem g_le (i : ℕ) (t : ℝ) : g i t ≤ 3 := by
  apply (add_le_add (b_le i t) (v_le i t)).trans
  norm_num [theta]

theorem hasDerivAt_V (i : ℕ) (t : ℝ) :
    HasDerivAt (V i) (v i t * V i t) t := by
  have hp := slow_pos i t
  have hn : 1 + slow i t ≠ 0 := by positivity
  apply ((((hasDerivAt_const t (1:ℝ)).fun_div
    ((hasDerivAt_slow i t).const_add 1) hn).const_add 1).div_const 2).congr_deriv
  rw [v,V]
  field_simp
  ring

theorem hasDerivAt_WV (T : ℝ) (i : ℕ) (t : ℝ) :
    HasDerivAt (fun s => W T i s * V i s) (g i t * (W T i t * V i t)) t := by
  apply ((hasDerivAt_W T i t).fun_mul (hasDerivAt_V i t)).congr_deriv
  rw [g]
  ring

end LogRank.Square.Fast.Brook
