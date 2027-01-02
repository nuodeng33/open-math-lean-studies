module

public import LogRank.AxisFlowBase

/-! The slot index bounds the squared singular value from both sides. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.AxisFlow

open Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook Real
open scoped Classical
variable {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z]
    {V : Matrix I J ℝ} {F : Matrix I I ℝ}
    {a N i o h : ℕ} {κ t n : ℝ}

def pace (i : ℕ) (t : ℝ) := (exp t / (16:ℝ)^i)^2

theorem pace_pos (i : ℕ) (t : ℝ) : 0 < pace i t := by
  unfold pace
  positivity

theorem pace_exp (i : ℕ) (t : ℝ) :
    pace i t = exp (-2 * (bandTime i - t)) := by
  rw [pace,← exp_bandTime,← Real.exp_sub,← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem cutoff_step (a i : ℕ) (hk : 0 < κ) :
    cutoff a κ i = (16:ℝ)^(2*a) * cutoff a κ (i+1) := by
  rw [cutoff,cutoff,Nat.mul_add,Nat.mul_one,pow_add,Nat.mul_comm 2,pow_mul]
  field_simp
  exact (pow_mul _ _ _).symm

theorem cutoff_pace (a i : ℕ) (hk : 0 < κ) (t : ℝ) :
    (κ * exp ((a:ℝ)*t))^2 * cutoff a κ i = pace i t ^ a := by
  rw [cutoff,Real.exp_natCast_mul,Nat.mul_comm a,pow_mul]
  conv_rhs => rw [pace,← pow_mul,Nat.mul_comm 2,pow_mul,div_pow]
  field_simp

theorem ceiling_le (a i : ℕ) (hk : 0 < κ) (hm : κ^2 * Angle.mass V ≤ 1) :
    Helio.ceiling V (cutoff a κ) i ≤ (16:ℝ)^(2*a) * cutoff a κ i := by
  cases i with
  | zero =>
    rw [Helio.ceiling,cutoff,Nat.mul_zero,pow_zero,one_mul]
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    rw [← one_div,le_div_iff₀ (by positivity),mul_comm]
    exact hm
  | succ i =>
    rw [Helio.ceiling,cutoff_step a i hk]

theorem axis_upper (a N : ℕ) (hk : 0 < κ) (hm : κ^2 * Angle.mass V ≤ 1) (k : I) :
    (Arc.Sharp.axis V).d k ≤
      (16:ℝ)^(2*a) * cutoff a κ (clock V a κ N k) :=
  (Helio.slot_input V (cutoff_anti a hk) (clock_bound V a κ N k) k rfl).trans
    (ceiling_le a _ hk hm)

theorem x_upper (a N : ℕ) (hk : 0 < κ) (hm : κ^2 * Angle.mass V ≤ 1) (t : ℝ) (k : I) :
    x V a κ t k ^ 2 ≤ (16:ℝ)^(2*a) * pace (clock V a κ N k) t ^ a := by
  rw [x_sq,← cutoff_pace a _ hk,mul_left_comm ((16:ℝ)^(2*a))]
  exact mul_le_mul_of_nonneg_left (axis_upper a N hk hm k) (sq_nonneg _)

theorem x_lower (V : Matrix I J ℝ) (a : ℕ) (hk : 0 < κ) (t : ℝ) (k : I)
    (hi : clock V a κ N k ≤ N) :
    pace (clock V a κ N k) t ^ a ≤ x V a κ t k ^ 2 := by
  rw [x_sq,← cutoff_pace a _ hk]
  exact mul_le_mul_of_nonneg_left ((clock_le V a hk hi k).mp le_rfl) (sq_nonneg _)

end LogRank.AxisFlow
