module

public import LogRank.AxisFlowSlot

/-! Upper estimates on every ridge eigenvalue, including the terminal complement. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.AxisFlow

open Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook Real
open scoped Classical
variable {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z]
    {V : Matrix I J ℝ} {F : Matrix I I ℝ}
    {a N i o h : ℕ} {κ t n : ℝ}

theorem power_cap (ha : a = 1 ∨ a = 2) :
    (16:ℝ)^(2*a) ≤ 2^16 := by
  rcases ha with rfl|rfl <;> norm_num

theorem j_pace (ha : a = 1 ∨ a = 2) (hk : 0 < κ)
    (hm : κ^2 * Angle.mass V ≤ 1) (N : ℕ) (n : ℝ) (k : I) :
    j V a κ n k ≤ 2^16 * pace (clock V a κ N k) n := by
  rcases le_total (pace (clock V a κ N k) n) 1 with h|h
  · have hp := pow_le_of_le_one (pace_pos (clock V a κ N k) n).le h (by omega : a ≠ 0)
    exact (j_le_sq _ _ _ _ _).trans ((x_upper a N hk hm n k).trans
      (mul_le_mul (power_cap ha) hp (pow_nonneg (pace_pos _ _).le _) (by norm_num)))
  exact (j_le_one _ _ _ _ _).trans (one_le_mul_of_one_le_of_one_le (by norm_num) h)

theorem j_tail (ha : a = 1 ∨ a = 2) (hk : 0 < κ)
    (hm : κ^2 * Angle.mass V ≤ 1) (N : ℕ) (n : ℝ) (k : I) :
    j V a κ n k ≤ 2^16 * exp (-2 * max (bandTime (clock V a κ N k) - n) 0) := by
  rcases le_total 0 (bandTime (clock V a κ N k)-n) with hh|hh
  · rw [max_eq_left hh,← pace_exp]
    exact j_pace ha hk hm N n k
  rw [max_eq_right hh,mul_zero,exp_zero,mul_one]
  exact (j_le_one _ _ _ _ _).trans (by norm_num)

theorem pace_wave (i : ℕ) (hn : n ≤ t+1) :
    pace i n * wave i t ≤ 16 := by
  have he : exp n ≤ exp t * 4 := by
    apply (exp_le_exp.mpr hn).trans
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left (exp_one_lt_three.le.trans (by norm_num)) (exp_pos _).le
  rw [pace,wave_eq,← mul_pow]
  have h : exp n / (16:ℝ)^i * ((16:ℝ)^i / exp t) ≤ 4 := by
    rw [← mul_div_assoc,div_mul_cancel₀ _ (by positivity),div_le_iff₀ (exp_pos _),mul_comm]
    exact he
  exact (pow_le_pow_left₀ (by positivity) h 2).trans (by norm_num)

theorem head_le (ha : a = 1 ∨ a = 2) (hk : 0 < κ)
    (hm : κ^2 * Angle.mass V ≤ 1) (N : ℕ) (hn : n ≤ t+1) (k : I) :
    j V a κ n k ≤ 2^24 * W (bandTime (N+1)) (clock V a κ N k) t := by
  let i := clock V a κ N k
  have h := wave_pos i t
  have hT := wave_pos i (bandTime (N+1))
  have hu : j V a κ n k * wave i t ≤ 2^16*16 :=
    (mul_le_mul_of_nonneg_right (j_pace ha hk hm N n k) h.le).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (pace_wave i hn) (by norm_num))
  change j V a κ n k ≤ 2^24 * W _ i _
  rw [Brook.W,← mul_div_assoc,le_div_iff₀ (by positivity),mul_add,mul_one]
  linarith only [hu,hT,j_le_one V a κ n k]

theorem head_ratio (ha : a = 1 ∨ a = 2) (hk : 0 < κ)
    (hm : κ^2 * Angle.mass V ≤ 1) (N : ℕ) (hn : n ≤ t+1) (k : I) :
    j V a κ n k / W (bandTime (N+1)) (clock V a κ N k) t ≤ 2^24 :=
  (div_le_iff₀ (W_pos _ _ _)).mpr (head_le ha hk hm N hn k)

end LogRank.AxisFlow
