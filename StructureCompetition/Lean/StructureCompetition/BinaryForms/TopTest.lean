module

public import StructureCompetition.BinaryForms.TopBound

/-! Align the extremal harmonic with the complex leading mode. Its projection norm, equality case and support test are explicit. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]}

theorem top_nonneg (d : ℕ) (P : ℝ[X]) : 0≤topAmplitude d P := by
  unfold topAmplitude
  positivity

theorem matching_wave (hp : Form d P) :
    ∃ a, pair d P (wave d a)=topAmplitude d P*2^(d-1) := by
  let z := Polynomial.aeval Complex.I P
  have h : cis (-z.arg)*z=↑‖z‖ := by
    have hv : ↑‖z‖*cis z.arg=z := Complex.norm_mul_exp_arg_mul_I z
    calc
      _ = cis (-z.arg)*(↑‖z‖*cis z.arg) := congrArg (cis (-z.arg)*·) hv.symm
      _ = _ := by rw [cis_neg,mul_left_comm,inv_mul_cancel₀ (cis_ne _),mul_one]
  refine ⟨-z.arg,?_⟩
  rw [pair_comm,wave_eval hp,h,Complex.ofReal_re,topAmplitude,div_mul_cancel₀ _ (by positivity)]

theorem top_projection (hp : Form d P) (hd : 0<d) :
    topAmplitude d P^2≤energy d P/2^(d-1) := by
  obtain ⟨a,ha⟩ := matching_wave hp
  have hh := pair_square_le hp (wave d a)
  rw [ha,wave_energy hd,mul_pow] at hh
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0<(2:ℝ)^(d-1))
  linarith only [hh]

theorem top_control (hp : Form d P) (hf : Feasible d P) (hd : 3≤d) :
    topAmplitude d P≤1 ∧ (topAmplitude d P=1 → Harmonic d P) := by
  have hv : 0<d := by omega
  obtain ⟨A,h⟩ := fourier_data hv hp
  have he := h.top_bound hd hf
  have hi := top_projection hp hv
  have hc := cost_large hd
  constructor
  · have hl := mul_nonneg (zero_lt_one.trans hc).le (sub_nonneg.mpr hi)
    exact le_of_sq_le_sq (by linarith only [hl,he]) zero_le_one
  intro hu
  rw [hu,one_pow,sub_self] at he
  have hz := nonpos_of_mul_nonpos_right he (zero_lt_one.trans hc)
  have hr := (div_le_one (by positivity : 0<(2:ℝ)^(d-1))).mp (sub_nonpos.mp hz)
  obtain ⟨a,ha⟩ := matching_wave hp
  rw [hu,one_mul] at ha
  refine ⟨a,sub_eq_zero.mp ((energy_zero_iff (hp.sub (wave_form _ _))).mp ?_)⟩
  apply le_antisymm _ (energy_nonneg _ _)
  rw [energy_difference,ha,wave_energy hv]
  linarith only [hr]

theorem Balanced.top_test (h : Balanced d P) :
    topAmplitude d P≤energy d P/2^(d-1) := by
  obtain ⟨hp,_,hs⟩ := supporting_iff.mpr h
  obtain ⟨a,ha⟩ := matching_wave hp
  rw [le_div_iff₀ (by positivity),←ha]
  exact hs _ (wave_form _ _) (wave_feasible _ _)

theorem Balanced.top_bound (h : Balanced d P) (hd : 3≤d) (hn : ¬Harmonic d P) :
    topAmplitude d P≤1/((d:ℝ)-3+2/d) := by
  have hp := (supporting_iff.mpr h).1
  have hf := (supporting_iff.mpr h).2.1.le
  obtain ⟨A,hA⟩ := fourier_data (by omega : 0<d) hp
  obtain ⟨hu,he⟩ := top_control hp hf hd
  have ht := sub_pos.mpr (lt_of_le_of_ne hu (fun eq => hn (he eq)))
  have hc := cost_large hd
  have hi := mul_le_mul_of_nonneg_left h.top_test (zero_lt_one.trans hc).le
  rw [show (d:ℝ)-3+2/d=tailCost d-1 by unfold tailCost;ring,le_div_iff₀ (sub_pos.mpr hc)]
  apply le_of_mul_le_mul_right _ ht
  linarith only [hi,hA.top_bound hd hf]

end
end StructureCompetition.BinaryForms
