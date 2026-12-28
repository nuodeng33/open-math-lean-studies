module

public import StructureCompetition.BinaryForms.Congruence

/-! Equivalent first-order tests on the spectral sphere. The test on tangent directions does not assume local optimality. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P Q : ℝ[X]} {S : Finset ℝ} {w : ℝ → ℝ}

def CriticalPoint (d : ℕ) (P : ℝ[X]) :=
  Form d P ∧ spectral d P=1 ∧ ∀ Q, Form d Q → pair d P Q=0 →
    ∃ s∈contacts d P, 0≤traceForm d P s*traceForm d Q s

def FirstOrder (d : ℕ) (P : ℝ[X]) :=
  Form d P ∧ spectral d P=1 ∧ ∀ Q, Form d Q →
    (∀ s∈contacts d P, traceForm d P s*traceForm d Q s≤0) → pair d P Q≤0

def Supporting (d : ℕ) (P : ℝ[X]) :=
  Form d P ∧ spectral d P=1 ∧ ∀ Q, Form d Q → Feasible d Q → pair d P Q≤energy d P

theorem CriticalPoint.first (h : CriticalPoint d P) : FirstOrder d P := by
  obtain ⟨hp,hu,hc⟩ := h
  refine ⟨hp,hu,fun Q hq he => ?_⟩
  by_contra! hn
  have hh := energy_pos hp (spectral_unit_ne hu)
  let r := pair d P Q/energy d P
  have hr : 0<r := div_pos hn hh
  have hz : pair d P (Q-r • P)=0 := by
    rw [pair_sub_right,pair_scale_right,←show energy d P=pair d P P from rfl]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hh.ne').symm
  obtain ⟨t,ht,hv⟩ := hc _ (hq.sub (hp.scale r)) hz
  rw [trace_sub,trace_scale] at hv
  linarith only [hv,he _ ht,hr,congrArg (fun x => r*x) (Active.square ht.2)]

theorem FirstOrder.supporting (h : FirstOrder d P) : Supporting d P := by
  obtain ⟨hp,hu,hc⟩ := h
  refine ⟨hp,hu,fun Q hq hf => ?_⟩
  have hh := hc _ (hq.sub hp) (by
    intro s hs
    have hv : traceForm d P s*traceForm d Q s≤1 := by
      apply (le_abs_self _).trans
      rw [abs_mul,show |traceForm d P s|=1 from hs.2,one_mul]
      exact (trace_le _ _ _).trans hf
    rw [trace_sub,mul_sub,←sq,Active.square hs.2]
    exact sub_nonpos.mpr hv)
  rw [pair_sub_right,sub_nonpos] at hh
  exact hh

theorem Supporting.first (h : Supporting d P) : FirstOrder d P := by
  obtain ⟨hp,hu,hc⟩ := h
  refine ⟨hp,hu,fun Q hq he => vanishing_error (b := energy d P) (fun ε hε => ?_)⟩
  let W := Q-ε • P
  have hw : Form d W := hq.sub (hp.scale _)
  have hi : ∀ s∈contacts d P, traceForm d P s*traceForm d W s<0 := by
    intro s hs
    unfold W
    rw [trace_sub,trace_scale]
    linarith only [he s hs,hε,congrArg (fun z : ℝ => ε*z) (Active.square hs.2)]
  obtain ⟨t,ht,hpos⟩ := ((inward_feasible hu.le hi).and
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t from self_mem_nhdsWithin)).exists
  rw [trial,smul_zero,add_zero] at ht
  have hv := hc _ (hp.add (hw.scale t)) ht
  rw [pair_add_right,pair_scale_right] at hv
  have he' : pair d P W≤0 := by
    apply le_of_mul_le_mul_left _ hpos
    rw [mul_zero]
    linarith only [hv,show energy d P=pair d P P from rfl]
  unfold W at he'
  rw [pair_sub_right,pair_scale_right,sub_nonpos] at he'
  exact he'

theorem Support.critical (h : Support d P S w) : CriticalPoint d P := by
  refine ⟨h.form,h.unit,fun Q _ he => ?_⟩
  by_contra! hn
  have hh : pair d P Q<0 := by
    rw [h.pairing]
    refine Finset.sum_neg (fun s hs => ?_) h.nonempty
    rw [mul_assoc]
    exact mul_neg_of_pos_of_neg (h.pos s hs) (hn s (h.active _ hs))
  exact hh.ne he

end
end StructureCompetition.BinaryForms
