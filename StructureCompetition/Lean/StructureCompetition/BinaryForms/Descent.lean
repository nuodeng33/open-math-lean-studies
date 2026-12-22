module

public import StructureCompetition.BinaryForms.ImprovingRay

/-! Every noncritical form and every balanced form on a nontrivial flat part of the spectral ball improves quadratically. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P Q : ℝ[X]}

theorem noncritical_gain (hp : Form d P) (hu : spectral d P=1) (hb : ¬Balanced d P) :
    EnergyGain d P 2 := by
  have hc : ¬CriticalPoint d P := critical_iff.not.mpr hb
  rw [CriticalPoint,and_iff_right hp,and_iff_right hu] at hc
  push Not at hc
  obtain ⟨Q,hq,hz,hi⟩ := hc
  have hn : Q≠0 := by
    intro e
    obtain ⟨s,hs,he⟩ := spectral_contact d P
    have h := hi s ⟨hs,he.trans hu⟩
    simp [e,traceForm,hom] at h
  apply gain_feasible hp hq hn hz.ge
  simpa only [trial,add_zero,smul_zero,Feasible] using inward_feasible hu.le hi

theorem feasible_chord (hp : Feasible d P) (hq : Feasible d Q)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : Feasible d (P+t • (Q-P)) := by
  refine (spectral_le_iff _ _ _).mpr (fun s => ?_)
  rw [trace_add,trace_scale,trace_sub,show traceForm d P s+t*(traceForm d Q s-traceForm d P s)=
    (1-t)*traceForm d P s+t*traceForm d Q s by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  exact (add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr ht.2)
    ((trace_le _ _ _).trans hp)) (mul_le_of_le_one_right ht.1
    ((trace_le _ _ _).trans hq))).trans_eq (sub_add_cancel _ _)

theorem competitor_gain (hb : Balanced d P) (hq : Form d Q) (hf : Feasible d Q) (hne : P≠Q)
    (he : ∀ t∈contacts d P, traceForm d Q t=traceForm d P t) :
    EnergyGain d P 2 := by
  obtain ⟨S,w,h⟩ := hb
  have hz := h.reduction (fun t ht => he t (h.active _ ht))
  have hv : 0≤pair d P (Q-P) := by
    rw [pair_sub_right]
    rw [pair_sub_right] at hz
    linarith only [hz]
  apply gain_feasible h.form (hq.sub h.form) (sub_ne_zero.mpr hne.symm) hv
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  exact feasible_chord h.unit.le hf ⟨ht.1.le,ht.2⟩

end
end StructureCompetition.BinaryForms
