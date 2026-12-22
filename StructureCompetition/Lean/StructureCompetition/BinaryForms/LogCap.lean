module

public import StructureCompetition.BinaryForms.FiniteRestriction
public import Mathlib.Analysis.Real.Pi.Bounds

/-! A single term in the exponential series bounds the entire factorial contribution uniformly in the number of lost arcs. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d m r : ℕ}

theorem cap_exponential (hd : 0<d) (r : ℕ) :
    productCap d r ≤ 4*Real.sqrt d^(r+2)*Real.exp (Real.sqrt d/2) := by
  have he := Real.pow_div_factorial_le_exp (Real.sqrt d/2) (by positivity) (r+1)
  have hv := mul_le_mul_of_nonneg_left he (by positivity : 0≤4*Real.sqrt d^(r+2))
  apply le_trans _ hv
  have hh : ((d:ℝ)/2)^(r+1)=Real.sqrt d^(r+1)*(Real.sqrt d/2)^(r+1) := by
    rw [←mul_pow,←mul_div_assoc,←sq,Real.sq_sqrt (by positivity)]
  rw [productCap,hh,pow_succ (Real.sqrt d) (r+1)]
  exact le_of_eq (by ring)

theorem log_cap (hd : 0<d) (r : ℕ) :
    log (productCap d r) ≤ 3+((r:ℝ)+2)*(log d/2)+Real.sqrt d/2 := by
  have he := Real.log_le_log (cap_pos hd r) (cap_exponential hd r)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_exp,Real.log_pow,Real.log_sqrt (by positivity)] at he
  push_cast at he
  linarith only [he,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

theorem log_restriction (hd : 6≤d) (hm : d≤2*m)
    (he : 2*m/(π*d)*productCap d r^(-((r:ℝ)/m))≤1/((d:ℝ)-3+2/d)) :
    (m:ℝ)*(log d-7) ≤ r*(3+((r:ℝ)+2)*(log d/2)+Real.sqrt d/2) := by
  have hd' : (6:ℝ)≤d := by exact_mod_cast hd
  have hp := cap_pos (by omega : 0<d) r
  have hm' : (d:ℝ)≤2*m := by exact_mod_cast hm
  have hv : (0:ℝ)<m := by linarith only [hd',hm']
  have hh : (d:ℝ)/2≤(d:ℝ)-3+2/d := by linarith only [hd',show (0:ℝ)≤2/d by positivity]
  have hu : 1/((d:ℝ)-3+2/d)≤2/(d:ℝ) := by
    rw [div_le_div_iff₀ (by linarith only [hh,hd']) (by positivity)]
    linarith only [hh]
  have hl : 1/π≤2*m/(π*d) := by
    rw [div_le_div_iff₀ pi_pos (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hm' pi_pos.le]
  have hb := (mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hp.le
    (-((r:ℝ)/m)))).trans (he.trans hu)
  have hg := Real.log_le_log (by positivity) hb
  rw [Real.log_mul (by positivity) (by positivity),Real.log_div (by norm_num) pi_pos.ne',
    Real.log_one,Real.log_rpow hp,Real.log_div (by norm_num) (by positivity)] at hg
  have hk := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<2*π)
  rw [Real.log_mul (by norm_num) pi_pos.ne'] at hk
  have ho := mul_le_mul_of_nonneg_right hg hv.le
  rw [add_mul,mul_right_comm (-((r:ℝ)/m)),neg_mul,div_mul_cancel₀ _ hv.ne'] at ho
  linarith only [ho,mul_le_mul_of_nonneg_right (show log 2+log π≤7 by linarith only [hk,pi_lt_four]) hv.le,
    mul_le_mul_of_nonneg_left (log_cap (by omega : 0<d) r) (Nat.cast_nonneg r : 0≤(r:ℝ))]

end
end StructureCompetition.BinaryForms
