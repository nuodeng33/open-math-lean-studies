module

public import StructureCompetition.BinaryForms.HarnackModes
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Elementary lower bounds on binomial coefficients and the starting logarithmic margin at one million. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d j k : ℕ} {P : ℝ[X]} {R : ℝ}

theorem choose_geometric (hr : 1≤R) (hj : R*j≤d) :
    R^j≤(d.choose j:ℝ) := by
  induction j generalizing d with
  | zero => simp
  | succ j ih =>
    have hp := zero_lt_one.trans_le hr
    cases d with
    | zero =>
      rw [Nat.cast_zero] at hj
      exact ((show 0<R*((j+1:ℕ):ℝ) by positivity).not_ge hj).elim
    | succ d =>
      have hv := Nat.add_one_mul_choose_eq d j
      have ht : ((d+1:ℕ):ℝ)*d.choose j=((d+1).choose (j+1):ℝ)*((j+1:ℕ):ℝ) := by
        exact_mod_cast hv
      apply (mul_le_mul_iff_left₀ (show 0<((j+1:ℕ):ℝ) by positivity)).mp
      rw [←ht,pow_succ,mul_assoc,mul_comm (R^j)]
      have hh : R*j≤d := by push_cast at hj;linarith only [hr,hj]
      exact mul_le_mul hj (ih hh) (by positivity) (by positivity)

theorem choose_rises (hj : j≤k) (hk : k≤d/2) : d.choose j≤d.choose k := by
  induction k, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem log_forty_eight : 15/4<log 48 := by
  rw [show (48:ℝ)=2^4*3 by norm_num,Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  push_cast
  linarith only [Real.log_two_gt_d9,Real.log_three_gt_d9]

theorem million_log (hd : 10^6≤d) : 12<log ((d:ℝ)/3) := by
  have hh : (10:ℝ)^6≤d := by exact_mod_cast hd
  have he : exp 1≤11/4 := by linarith only [Real.exp_one_lt_d9]
  rw [Real.lt_log_iff_exp_lt (by positivity),show (12:ℝ)=((12:ℕ):ℝ)*1 by norm_num,
    Real.exp_natCast_mul]
  apply lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos 1).le he _)
  linarith only [hh]

def logLoss (d : ℕ) (P : ℝ[X]) := -log (relativeEnergy d P)

theorem Balanced.loss_large (h : Balanced d P) (hd : 10^6≤d) (hn : ¬Harmonic d P) :
    12<logLoss d P := by
  have ht := Real.log_le_log (relative_positive h) (h.coarse_energy (by omega) hn)
  rw [show 3/(d:ℝ)=((d:ℝ)/3)⁻¹ by rw [inv_div],Real.log_inv] at ht
  exact (million_log hd).trans_le (le_neg.mpr ht)

end
end StructureCompetition.BinaryForms
