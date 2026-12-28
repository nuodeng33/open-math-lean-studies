module
public import Ch6Upper.Plane56AxisNormalize
public import Ch6Upper.Plane56DominantTranslate
public import Hist56.Canonical

@[expose] public section

/-! Normalize without changing the chronological label. Reconstruct a
parameter vector in the corresponding original chart before projection. -/
namespace Ch6Upper.Plane56.Dominant
open Polynomial StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps
open MF25.ChapterSix.PhysicalWord MF25.ChapterSix.UpperComplete MF25.ChapterSix.RealHistory
open MF25.ChapterSix.HistoryJets MF25.ChapterSix.Quartic
open Ch6Upper.Plane56.Axis Ch6Upper.Plane56.ThinError MultiplicationBudget.DropUnion
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000

theorem scale_one (x : BoundarySpace) :
    make (scaledRows x 1) = C ((x 56)⁻¹) * make (avoidDecode x) := by
  ext j
  rw [coeff_C_mul]
  by_cases up : j < 57
  · let i : Fin 57 := ⟨j,up⟩
    change (make (scaledRows x 1)).coeff i.val = (x 56)⁻¹ * (make (avoidDecode x)).coeff i.val
    simp only [make_get,scaledRows,one_pow,mul_one,div_eq_mul_inv,avoidDecode]
    exact mul_comm _ _
  · rw [make_high _ (by omega),make_high _ (by omega),mul_zero]

theorem normalized_word {x : BoundarySpace} {l : GateWord} (hx : x 56 ≠ 0)
    (hw : word56 l (avoidDecode x)) :
    word56 l (fun i => (straight x 1).coeff i.val) := by
  obtain ⟨_,V,hV,hq⟩ := hw
  have hv : make (scaledRows x 1) ∈ V := by
    rw [scale_one]
    exact mul_C_mem _ hq
  have me : make (fun i : Fin 57 => (straight x 1).coeff i.val) = straight x 1 :=
    make_inv (Nat.lt_succ_of_le (straight_cap _ _))
  unfold word56
  rw [me]
  exact ⟨((straight_head hx 1).1.trans_ne one_ne_zero),_,translated_history hV (offset x 1),
    Submodule.mem_map.mpr ⟨_,hv,rfl⟩⟩

theorem into_reduced {x : BoundarySpace} (hx : x 56 ≠ 0)
    (h : x ∈ lift (wordUnion56 listed32)) :
    project (straight x 1) ∈ rawHorizontal ∪ rawTilted := by
  obtain ⟨l,hl,hw⟩ := h
  obtain ⟨i,rfl⟩ := has_name hl
  obtain ⟨v,_,eq,_⟩ := canonical_target_of_history i _ (normalized_word hx hw)
  have me : make (fun j : Fin 57 => (straight x 1).coeff j.val) = straight x 1 :=
    make_inv (Nat.lt_succ_of_le (straight_cap _ _))
  rw [me] at eq
  have hn : normalized (originalOutput i v) := eq.symm ▸ straight_head hx 1
  rcases i with i|i
  · exact Or.inl ⟨i,v,hn,congrArg project eq⟩
  · exact Or.inr ⟨i,v,hn,congrArg project eq⟩

#print axioms scale_one
#print axioms normalized_word
#print axioms into_reduced
end
end Ch6Upper.Plane56.Dominant
