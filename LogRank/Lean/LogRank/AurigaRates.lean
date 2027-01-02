module

public import LogRank.AurigaBase

/-! Separate output and input singular thresholds in a common time window. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Auriga

open Real Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook
open scoped Classical
variable {I J L H D Z : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype H]
    [Fintype D] [Fintype Z]
    {d h n N : ℕ} {a t κ τ U V W : ℝ}

variable {i b : ℕ}

theorem input_rate (ha : 0 < a) (hi : a ≤ weight t i) :
    exp t * a^2 ≤ (16:ℝ)^i := by
  have h : a^2 ≤ exp (bandTime i - t) := by
    apply (pow_le_pow_left₀ ha.le hi 2).trans
    rw [weight,rate,← pow_mul,← exp_natCast_mul]
    apply exp_le_exp.mpr
    norm_num
    linarith only [le_max_left (t - bandTime i) (0:ℝ)]
  rw [exp_sub,exp_bandTime,le_div_iff₀ (exp_pos _),mul_comm] at h
  exact h

theorem output_rate (ha : a ≤ 1) (hi : rate t i < a) :
    bandTime i < t ∧ (16:ℝ)^i ≤ exp t * a^4 := by
  have h : bandTime i < t := by
    by_contra hn
    have hh := hi.trans_le ha
    rw [rate,max_eq_right (sub_nonpos.mpr (le_of_not_gt hn)),neg_zero,zero_div,exp_zero] at hh
    exact lt_irrefl _ hh
  have hl := pow_le_pow_left₀ (rate_pos t i).le hi.le 4
  rw [rate,max_eq_left (sub_nonneg.mpr h.le),← exp_natCast_mul] at hl
  have he : (4:ℕ) * (-(t-bandTime i)/4) = bandTime i - t := by push_cast; ring
  rw [he,exp_sub,exp_bandTime,div_le_iff₀ (exp_pos _),mul_comm] at hl
  exact ⟨h,hl⟩

def hiPrice (b : ℕ) (κ t a : ℝ) :=
  (16:ℝ)^(2*b) * (((exp t * a^2)^b * κ)^2)⁻¹

def loPrice (b : ℕ) (κ t a : ℝ) :=
  ((exp t * a^4)^b * κ)^2

theorem hi_nn (b : ℕ) (κ t a : ℝ) : 0 ≤ hiPrice b κ t a := by
  unfold hiPrice
  positivity

theorem lo_nn (b : ℕ) (κ t a : ℝ) : 0 ≤ loPrice b κ t a := by
  unfold loPrice
  positivity

theorem couple (hb : b = 1 ∨ b = 2) (hk : 0 < κ) (ha : 0 < a) (ha' : a ≤ 1) (t : ℝ) :
    hiPrice b κ t a * loPrice b κ t a ≤ 2^16 * a^2 := by
  have he : hiPrice b κ t a * loPrice b κ t a =
      (16:ℝ)^(2*b) * (a^2)^(2*b) := by
    unfold hiPrice loPrice
    rw [show exp t * a^4 = exp t * a^2 * a^2 by ring,
      mul_pow (exp t * a^2) (a^2),mul_right_comm ((exp t * a^2)^b),
      mul_pow _ ((a^2)^b),Nat.mul_comm 2 b,pow_mul (a^2) b]
    field_simp
  rw [he]
  exact mul_le_mul (AxisFlow.power_cap hb)
    (pow_le_of_le_one (sq_nonneg _) (pow_le_one₀ ha.le ha') (by omega : 2*b ≠ 0))
    (by positivity) (by norm_num)

end LogRank.Auriga
