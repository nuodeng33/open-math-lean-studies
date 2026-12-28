module
public import Hist56.RegisterPrefix
public import StructureCompetition.PencilSelection.PairTranslation

@[expose] public section

/-! A translated circuit has a recorder with the same labels. This
statement includes the pivots that were created by cancellation. -/
namespace Ch6Upper.Plane56.Dominant
open Polynomial StructureCompetition.PencilSelection MF25.ChapterSix.PhysicalWord
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 22000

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

private theorem zero_pivot (l : GateWord) : 0 ∈ gatePivots l := by
  induction l with
  | nil => simp [gatePivots]
  | cons e l ih =>
    rcases e with ⟨a,b,z⟩
    exact Finset.mem_insert_of_mem ih

theorem translated_history {l : GateWord} {V : Reg} (h : GateHistory l V) (r : ℝ) :
    GateHistory l (V.map (taylor r)) := by
  induction h with
  | start => rw [taylor_initial]; exact GateHistory.start
  | @push l W p q a b z hw hp hq ha hb hn step pay ih =>
    have whole : GateHistory ((a,b,z)::l) (augment W (p*q)) :=
      .push hw hp hq ha hb hn step pay
    obtain ⟨w,hm,dw⟩ := whole.realize (show z ∈ gatePivots ((a,b,z)::l) from Finset.mem_insert_self ..)
    have hz : z ∉ gatePivots l := step.2.2.2.2.1
    have hpz : 0 < z := Nat.pos_of_ne_zero (fun e => hz (e.symm ▸ zero_pivot l))
    have nz : w ≠ 0 := fun he => by rw [he,natDegree_zero] at dw; omega
    obtain ⟨_,_,gr,_⟩ := hw.funded
    have fresh : w ∉ W := fun hv => hz (dw ▸ gr.shape w hv nz)
    have eq : augment W (p*q) = augment W w := change_readout hm fresh
    have he : (augment W (p*q)).map (taylor r) = (augment W w).map (taylor r) :=
      congrArg (fun U : Reg => U.map (taylor r)) eq
    simp only [augment,Submodule.map_sup,Submodule.map_span,Set.image_singleton,taylor_mul] at he
    rw [eq,augment,Submodule.map_sup,Submodule.map_span,Set.image_singleton]
    exact gate_as_written ih (Submodule.mem_map.mpr ⟨_,hp.mem,rfl⟩)
      (Submodule.mem_map.mpr ⟨_,hq.mem,rfl⟩) ((natDegree_taylor p r).trans ha)
      ((natDegree_taylor q r).trans hb) step.2.2.2.1 hz hpz
      ((natDegree_taylor w r).trans dw) he

#print axioms translated_history
end
end Ch6Upper.Plane56.Dominant
