module

public import StructureCompetition.BinaryForms.ModeTail

/-! Keep the leading factor in the quarter-radius Harnack bound to obtain a summable exponential estimate. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d j : ℕ} {P : ℝ[X]} {A : ℕ → ℂ} {S : Finset ℝ} {b q : ℝ}

theorem prefactor (hd : 0<d) (hj : (j:ℝ)≤q/3) (hq : q≤d/20) :
    2*j<d ∧ 2*d/mode d j≤60/29 := by
  have he : 2*(j:ℝ)<d := by
    linarith only [hj,hq,(Nat.cast_pos.mpr hd : 0<(d:ℝ))]
  refine ⟨by exact_mod_cast he,?_⟩
  rw [mode,div_le_div_iff₀ (sub_pos.mpr he) (by norm_num)]
  linarith only [hj,hq]

theorem half_saving : 40/29≤exp (log 2*(3/5)) := by
  linarith only [Real.add_one_le_exp (log 2*(3/5)),Real.log_two_gt_d9]

theorem CriticalFrame.head_term (h : CriticalFrame d P b S) (ha : FourierData d P A)
    (hb : Balanced d P) (hd : 0<d) (hq : logLoss d P≤d/20)
    (hj : (j:ℝ)≤logLoss d P/3) :
    realAmplitude d A j≤(3/2)*exp (-3/5*logLoss d P)*4^j := by
  obtain ⟨hu,hv⟩ := prefactor hd hj hq
  apply (h.quarter_bound ha hu).trans
  have hp := h.top_positive
  rw [Real.rpow_def_of_pos (div_pos hp (by norm_num)),
    Real.log_div hp.ne' (by norm_num),sub_mul,Real.exp_sub,mul_comm _ ((4:ℝ)^j)]
  have hm : log (topAmplitude d P)*(3/5)≤ -3/5*logLoss d P := by
    unfold logLoss
    linarith only [Real.log_le_log hp (show topAmplitude d P≤relativeEnergy d P from hb.top_test)]
  rw [mul_assoc,mul_comm _ ((4:ℝ)^j)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←mul_div_assoc,div_le_iff₀ (Real.exp_pos _)]
  have hx := mul_le_mul hv (Real.exp_le_exp.mpr hm) (exp_pos _).le (by norm_num)
  exact hx.trans (by
    linarith only [mul_le_mul_of_nonneg_right half_saving
      (Real.exp_pos (-3/5*logLoss d P)).le])

theorem geometric_margin (hq : 12<q) :
    (3/2)*exp (-3/5*q)*∑ j∈Finset.range (lossIndex q), (4:ℝ)^j≤2*exp (-13/100*q) ∧
    2*exp (-13/100*q)<1/2 := by
  have hh := geom_sum_mul (4:ℝ) (lossIndex q)
  rw [lossIndex,pow_succ] at hh
  have ht : 0<q := by linarith only [hq]
  have hp : log 4*(⌊q/3⌋₊:ℝ)≤(47/100)*q := by
    have hc : log 4≤141/100 := by linarith only [Real.log_four_eq,Real.log_two_lt_d9]
    linarith only [mul_le_mul hc (Nat.floor_le (show 0≤q/3 by positivity))
      (Nat.cast_nonneg _ : 0≤(⌊q/3⌋₊:ℝ)) (by norm_num)]
  constructor
  · have hu : (3/2)*∑ j∈Finset.range (lossIndex q), (4:ℝ)^j ≤ 2*4^⌊q/3⌋₊ := by
      rw [lossIndex]
      linarith only [hh]
    rw [mul_right_comm (3/2:ℝ)]
    apply (mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans
    rw [mul_assoc,←Real.exp_log (by positivity : 0<(4:ℝ)^⌊q/3⌋₊),
      ←Real.exp_add,Real.log_pow]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hp])) (by norm_num)
  have hl : log 4<13/100*q := by
    linarith only [Real.log_four_eq,Real.log_two_lt_d9,hq]
  rw [neg_div,neg_mul,Real.exp_neg,←div_eq_mul_inv,
    div_lt_div_iff₀ (exp_pos _) (by norm_num)]
  linarith only [(Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<4)).mp hl]

end
end StructureCompetition.BinaryForms
