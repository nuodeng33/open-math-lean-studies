import ReverseFreeSystem
namespace MF25.ChapterSix.PhysicalWord
open Polynomial Set StructureCompetition.PencilSelection MF25.ChapterSix.RealHistory MF25.ChapterSix.HistoryJets
open scoped Polynomial
noncomputable section
def freeRows : GateWord → Params → RealRows
  | [], _ => firstRows
  | (a,b,z)::l, v =>
    let old := freeRows l v
    Function.update old z (nextRaw (gatePivots l) old a b z
      (v (l.length+1) 0) (v (l.length+1) 1))
def freeOutput (l : GateWord) (v : Params) : Pol :=
  ∑ i ∈ gatePivots l, C (v (l.length+1) 0 i) * (freeRows l v i)
theorem free_congr (l:GateWord) {v w:Params} (h:∀i, i≤l.length → v i=w i) :
    freeRows l v=freeRows l w := by
  induction l with
  | nil=>rfl
  | cons u l ih =>
    obtain ⟨a,b,z⟩:=u
    have sub:=ih (fun i hi=>h i (by simp only [List.length_cons];omega))
    have top:=h (l.length+1) (by rfl)
    simp only [freeRows,sub,top]
theorem old_row {a b z i} (l:GateWord) (v:Params) (h:i≠z) :
  freeRows ((a,b,z)::l) v i = freeRows l v i := Function.update_of_ne h ..
theorem new_row (a b z) (l:GateWord) (v:Params) :
  freeRows ((a,b,z)::l) v z=nextRaw (gatePivots l) (freeRows l v) a b z
      (v (l.length+1) 0) (v (l.length+1) 1) := Function.update_self ..
theorem assigned_coordinates {l r} (h:Assigned l r) : ∃v:Params,freeRows l v=r := by
  induction h with
  | start=>exact ⟨fun _ _ _=>0,rfl⟩
  | @step l r _ a b z A B ih =>
    obtain ⟨v,eq⟩:=ih
    let w : Params := Function.update v (l.length+1) (fun s=>if s=0 then A else B)
    have prev : freeRows l w=r := (free_congr l (w:=v) (by
      intro i hi
      exact Function.update_of_ne (by omega : i≠l.length+1) ..)).trans eq
    refine ⟨w,?_⟩
    rw [freeRows,prev]
    simp [w]
theorem readout {V D e} (g:GateRows V D e) {r:RealRows} (gr:represents V D r) {p:Pol} (hp:p∈V) :
    ∃ A:ℕ→ℝ, ∑ i∈D,C (A i)*r i=p := by
  have sub: under D r (p.natDegree+1) ≤ Submodule.span ℝ (r '' (D:Set ℕ)) := by
    apply Submodule.span_mono
    rintro _ ⟨i,hi,_,rfl⟩;exact ⟨i,hi,rfl⟩
  have hg:=sub (raw_lower_span g gr hp)
  obtain ⟨v,hv⟩:=(Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp hg
  exact ⟨v,by simpa only [Polynomial.smul_eq_C_mul] using hv⟩
/-- Converse in one parameter file, with all lower scalar coordinates free.
The nine forced high-row identities, not the gate choices or output reconstruction,
are the remaining distinction from the actual published chart specialization. -/
theorem word_lifts_to_free {l V} (g:GateHistory l V) (hl:l∈listed32) {p:Pol} (hp:p∈V) :
    ∃v:Params, represents V (gatePivots l) (freeRows l v) ∧ freeOutput l v=p := by
  obtain ⟨r,ha,hr,_⟩:=representation g (listed_simple l hl)
  obtain ⟨v,eq⟩:=assigned_coordinates ha
  obtain ⟨e,_,hg,_⟩:=g.funded
  obtain ⟨c,hc⟩:=readout hg hr hp
  let w : Params:=Function.update v (l.length+1) (fun _=>c)
  have prev : freeRows l w=r := (free_congr l (w:=v) (by
    intro i hi;exact Function.update_of_ne (by omega : i≠l.length+1) ..)).trans eq
  refine ⟨w,prev ▸ hr,?_⟩
  simpa only [freeOutput,prev,w,Function.update_self] using hc
#print axioms word_lifts_to_free
end
end MF25.ChapterSix.PhysicalWord
