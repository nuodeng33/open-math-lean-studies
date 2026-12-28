module

public import StructureCompetition.BinaryForms.Recognition

/-! Compactness of the spectral ball through bounded interpolation data. No coefficient topology on unrestricted polynomials is needed. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {S : Finset ℝ} {B : ℝ → ℝ[X]}

def synth (S : Finset ℝ) (B : ℝ → ℝ[X]) (x : ℝ → ℝ) := ∑ t ∈ S, x t • B t

theorem synth_form (hb : ∀ s, Form d (B s)) (S : Finset ℝ) (x : ℝ → ℝ) :
    Form d (synth S B x) :=
  natDegree_sum_le_of_forall_le _ _ (fun s _ => (hb s).scale _)

theorem synth_trace (d : ℕ) (S : Finset ℝ) (B : ℝ → ℝ[X]) (t : ℝ) :
    Continuous (fun x : ℝ → ℝ => traceForm d (synth S B x) t) := by
  simp only [synth,trace_sum,trace_scale]
  fun_prop

theorem synth_energy (d : ℕ) (S : Finset ℝ) (B : ℝ → ℝ[X]) :
    Continuous (fun x : ℝ → ℝ => energy d (synth S B x)) := by
  simp only [synth,energy_eq,finsetSum_coeff,smul_eq_C_mul,coeff_C_mul]
  fun_prop

def sampleBall (d : ℕ) (S : Finset ℝ) (B : ℝ → ℝ[X]) :=
  Icc (fun _ : ℝ => (-1:ℝ)) (fun _ => 1) ∩ {x | Feasible d (synth S B x)}

theorem sampleBall_compact (d : ℕ) (S : Finset ℝ) (B : ℝ → ℝ[X]) :
    IsCompact (sampleBall d S B) := by
  refine isCompact_Icc.inter_right ?_
  have eq : {x | Feasible d (synth S B x)} =
      ⋂ t : ℝ, {x | |traceForm d (synth S B x) t|≤1} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Feasible,spectral_le_iff]
  rw [eq]
  exact isClosed_iInter (fun t => isClosed_le (synth_trace _ _ _ t).abs continuous_const)

theorem sampleBall_nonempty (d : ℕ) (S : Finset ℝ) (B : ℝ → ℝ[X]) :
    (sampleBall d S B).Nonempty := by
  refine ⟨0,⟨fun x => neg_nonpos.mpr zero_le_one,fun x => zero_le_one⟩,
    (spectral_le_iff _ _ _).mpr ?_⟩
  intro t
  simp [synth,traceForm,hom]

theorem global_exists (d : ℕ) : ∃ P, GlobalMaximum d P := by
  let S := mesh (d+1)
  obtain ⟨B,hb,he⟩ := cardinal_forms (mesh_mem (d+1)) (mesh_card (Nat.succ_pos d))
  obtain ⟨x,hx,hm⟩ := (sampleBall_compact d S B).exists_isMaxOn
    (sampleBall_nonempty _ _ _) (synth_energy d S B).continuousOn
  refine ⟨synth S B x,synth_form hb S x,hx.2,fun Q hq hf => ?_⟩
  have eq : synth S B (traceForm d Q)=Q := (he Q hq).symm
  have hh : traceForm d Q∈sampleBall d S B := by
    have h (t) := abs_le.mp ((trace_le d Q t).trans hf)
    exact ⟨⟨fun t => (h t).1,fun t => (h t).2⟩,by simp only [Set.mem_ofPred_eq,eq,hf]⟩
  exact (congrArg (energy d) eq).symm.trans_le (hm hh)

end
end StructureCompetition.BinaryForms
