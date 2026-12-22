module

public import StructureCompetition.BinaryForms.Descent

/-! The signed pure-power and orthogonal-pair lower bounds, including the cubic exponent. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]}

theorem SingleAxis.gain (h : SingleAxis d P) (hd : 2≤d) : EnergyGain d P 2 := by
  obtain ⟨s,_,a,ha,rfl⟩ := h
  let t := s-π/2
  have ho : cos (s-t)=0 := by rw [show s-t=π/2 by unfold t;ring,cos_pi_div_two]
  apply gain_both ((axis_form d s).scale _) (axis_form d t) (axis_ne _ _)
  filter_upwards [abs_eventually_small] with z hz
  refine (spectral_le_iff _ _ _).mpr (fun x => ?_)
  rw [trace_add,trace_scale,trace_scale,axis_value,axis_value]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,ha,one_mul,abs_pow,abs_pow]
  exact (add_le_add (circle_power_le hd _)
    ((mul_le_of_le_one_left (by positivity) hz).trans (circle_power_le hd _))).trans_eq
    (axes_abs ho x)

theorem DoubleAxis.gain (h : DoubleAxis d P) (hd : 4≤d) : EnergyGain d P 2 := by
  obtain ⟨s,_,t,_,ho,a,b,ha,hb,rfl⟩ := h
  apply gain_both (axes_form d s t a b) (cross_form (by omega : 2≤d) s t) (cross_ne _ _ _)
  filter_upwards [abs_eventually_small] with z hz
  exact cross_feasible hd ho ha hb (hz.trans (by norm_num))

theorem DoubleAxis.cubic_gain (h : DoubleAxis 3 P) : EnergyGain 3 P 3 := by
  obtain ⟨s,_,t,_,ho,a,b,ha,hb,rfl⟩ := h
  refine ⟨1/256,by norm_num,?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with δ hδ
  obtain ⟨Q,hq,hf,hd,he⟩ := cubic_improvement ho ha hb hδ.1 hδ.2
  refine ⟨Q,hq,?_,?_⟩
  · exact (sq_le_sq₀ (bombieri_nonneg _ _) hδ.1.le).mp ((bombieri_sq _ _).trans_le hd)
  have hs := pow_le_pow_left₀ (spectral_nonneg _ _) hf 2
  rw [two_energy ho ha hb (by decide)]
  linarith only [hs,he]

end
end StructureCompetition.BinaryForms
