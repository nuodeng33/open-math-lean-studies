import CanonicalZeroRows
namespace MF25.ChapterSix.PhysicalWord
open Polynomial Set StructureCompetition.PencilSelection MF25.ChapterSix.RealHistory MF25.ChapterSix.HistoryJets
noncomputable section
/-- Both gate operands omit the constant column. The final readout has its own free constant. -/
def ZeroSlots (n : ℕ) (v : Params) : Prop := ∀ (i : ℕ) (_ : 1 ≤ i) (_ : i ≤ n) (side : ℕ), v i side 0 = 0
theorem canonical_coordinates {l r} (h:AssignedClean l r) :
    ∃v:Params, freeRows l v=r ∧ ZeroSlots l.length v := by
  induction h with
  | start => exact ⟨fun _ _ _=>0,rfl,fun _ _ _ _=>rfl⟩
  | @step l r _ a b z A B az bz ih =>
    obtain ⟨v,eq,sz⟩:=ih
    let w : Params := Function.update v (l.length+1) (fun s=>if s=0 then A else B)
    have prev : freeRows l w=r := (free_congr l (w:=v) (by
      intro i hi
      exact Function.update_of_ne (by omega : i≠l.length+1) ..)).trans eq
    refine ⟨w,?_,?_⟩
    · rw [freeRows,prev]
      simp [w]
    · intro i lo hi side
      by_cases h:i=l.length+1
      · subst i
        change ((Function.update v (l.length+1) (fun s=>if s=0 then A else B)) (l.length+1) side) 0=0
        rw [Function.update_self]
        split <;> assumption
      · have old : w i=v i := Function.update_of_ne h ..
        change w i side 0=0
        rw [old]
        exact sz i lo (by simp only [List.length_cons] at hi;omega) side
theorem word_lifts_canonical {l V} (g:GateHistory l V) (hl:l∈listed32) {p:Pol} (hp:p∈V) :
    ∃v:Params, ZeroSlots l.length v ∧ represents V (gatePivots l) (freeRows l v) ∧ freeOutput l v=p := by
  obtain ⟨r,ha,_,hr,_⟩:=representation_clean g (listed_simple l hl)
  obtain ⟨v,eq,sz⟩:=canonical_coordinates ha
  obtain ⟨e,_,hg,_⟩:=g.funded
  obtain ⟨c,hc⟩:=readout hg hr hp
  let w : Params:=Function.update v (l.length+1) (fun _=>c)
  have prev : freeRows l w=r := (free_congr l (w:=v) (by
    intro i hi;exact Function.update_of_ne (by omega : i≠l.length+1) ..)).trans eq
  refine ⟨w,?_,prev ▸ hr,?_⟩
  · intro i lo hi side
    have old : w i=v i := Function.update_of_ne (by omega : i≠l.length+1) ..
    change w i side 0=0
    rw [old]
    exact sz i lo hi side
  · simpa only [freeOutput,prev,w,Function.update_self] using hc
#print axioms word_lifts_canonical
end
end MF25.ChapterSix.PhysicalWord
