module
public import Hist56.RegisterPrefix
public import Ch6Upper.Plane56Trace

@[expose] public section

/-! Read a forward trace back into the original reverse-order recorder.
The eliminated register may be a readout other than the new product.
Its fresh degree guarantees that it generates the same extension. -/
namespace Ch6Upper.Plane56.Word
open Polynomial MultiplicationBudget StructureCompetition.PencilSelection
open StructureCompetition.IsolatedGaps MF25.ChapterSix.RealHistory
open MF25.ChapterSix.PhysicalWord
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

private lemma change_readout {V : Reg} {p r : ℝ[X]}
    (hr : r ∈ augment V p) (out : r ∉ V) : augment V p = augment V r := by
  refine le_antisymm ?_ (augment_le le_sup_left hr)
  apply augment_le le_sup_left
  obtain ⟨v,hv,w,hw,e⟩ := Submodule.mem_sup.mp hr
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hn : c ≠ 0 := by
    intro eq
    rw [eq,zero_smul,add_zero] at e
    exact out (e ▸ hv)
  have hy : c • p ∈ augment V r := by
    rw [← add_sub_cancel_left v (c • p),e]
    exact Submodule.sub_mem _ (new_mem _ _) (old_mem hv)
  have ht := (augment V r).smul_mem c⁻¹ hy
  rwa [inv_smul_smul₀ hn] at ht

def orderOK : GateWord → GateWord → Bool
  | _,[] => true
  | l,(a,b,d)::t => decide (b ≤ a ∧ d ∉ gatePivots l ∧ 0 < d) && orderOK ((a,b,d)::l) t

theorem Trace.record {V : Space ℝ} {l : List Step} {p : ℝ[X]}
    (h : Trace V l p) {past : GateWord} (prev : GateHistory past V)
    (ok : orderOK past l = true) :
    ∃ W : Reg, GateHistory (l.reverse ++ past) W ∧ p ∈ W := by
  induction h generalizing past with
  | finish hp => exact ⟨_,prev,hp⟩
  | @gate V p f g r a b d l hf hg df dg hr dr fresh _ ih =>
    rw [orderOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    have eq : augment V (f*g) = augment V r :=
      change_readout hr (fun h => fresh r h dr)
    have step := gate_as_written prev hf hg df dg ok.1.1 ok.1.2.1 ok.1.2.2 dr eq
    rw [←eq] at step
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ih step ok.2

theorem Trace.record56 {p : ℝ[X]} (h : Trace (inputs ℝ) gates p) :
    ∃ V : Reg, GateHistory gates.reverse V ∧ p ∈ V := by
  have e : inputs ℝ = StructureCompetition.PencilSelection.initial := by
    change Submodule.span ℝ ({1,X} : Set ℝ[X]) = _
    rw [Submodule.span_insert]
  rw [e] at h
  simpa only [List.append_nil] using h.record GateHistory.start (by decide +kernel)

theorem Trace.physical_word {p : ℝ[X]} (h : Trace (inputs ℝ) gates p)
    (hd : p.natDegree < 57) (hn : p.coeff 56 ≠ 0) :
    word56 gates.reverse (fun i => p.coeff i.val) := by
  unfold word56
  have me : make (fun i : Fin 57 => p.coeff i.val) = p := make_inv hd
  rw [me]
  exact ⟨hn,h.record56⟩

#print axioms Trace.record
#print axioms Trace.record56
#print axioms Trace.physical_word
end
end Ch6Upper.Plane56.Word
