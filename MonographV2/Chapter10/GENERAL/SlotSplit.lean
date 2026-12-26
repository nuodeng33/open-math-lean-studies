import CenteredSmooth
open Set Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
namespace MF01.General
noncomputable section

/-- Every active nonpivot coefficient is one exact independent free slot. -/
def freeSlot (m r i:ℕ) (hr:r<2*m+1) (hi:i<m+2)
    (hfree:¬(r<2*m ∧ i=r/2+1)) : FreeIndex m := by
  have hb : (m+2)*r+i<width m := by
    unfold width
    rw [Nat.mul_comm (2*m+1)]
    exact (Nat.add_lt_add_left hi _).trans_le
      (by rw [←Nat.mul_succ]; exact Nat.mul_le_mul_left _ hr)
  refine ⟨⟨_,hb⟩,?_⟩
  unfold isPivot
  simp only [Nat.mul_add_div (show m+2>0 by omega),Nat.div_eq_of_lt hi,add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hi]
  exact hfree

lemma freeSlot_row {m r i:ℕ} (hr:r<2*m+1) (hi:i<m+2) (hf:¬(r<2*m ∧ i=r/2+1)) :
    ((freeSlot m r i hr hi hf).val.val)/(m+2)=r := by
  simp [freeSlot,Nat.mul_add_div (show m+2>0 by omega),Nat.div_eq_of_lt hi]

lemma freeSlot_col {m r i:ℕ} (hr:r<2*m+1) (hi:i<m+2) (hf:¬(r<2*m ∧ i=r/2+1)) :
    ((freeSlot m r i hr hi hf).val.val)%(m+2)=i := by
  simp [freeSlot,Nat.mod_eq_of_lt hi]

lemma fillFree_slot {m r i:ℕ} (hr:r<2*m+1) (hi:i<m+2) (hf:¬(r<2*m ∧ i=r/2+1))
    (x:FreeIndex m→ℝ) : slots m (fillFree m x) r i=x (freeSlot m r i hr hi hf) := by
  unfold slots
  have hb : (m+2)*r+i<width m := (freeSlot m r i hr hi hf).val.isLt
  rw [dite_eq_left hb]
  unfold fillFree
  have hfree : ¬isPivot m ⟨(m+2)*r+i,hb⟩ := (freeSlot m r i hr hi hf).property
  rw [dite_eq_right hfree]
  rfl

abbrev SplitRest {m n:ℕ} (f:Fin n→FreeIndex m) := ({k : FreeIndex m // k∉Set.range f}→ℝ) × (Fin (2*m)→ℝ)
def insertSlots {m n:ℕ} (f:Fin n→FreeIndex m) (p:SplitRest f × (Fin n→ℝ)) : ChartAmbient m :=
  (fun k=>if h:∃ i,f i=k then p.2 (Classical.choose h) else p.1.1 ⟨k,h⟩,p.1.2)

def splitSlots {m n:ℕ} (f:Fin n→FreeIndex m) (x:ChartAmbient m) : SplitRest f × (Fin n→ℝ) :=
  (((fun k=>x.1 k.val),x.2),fun i=>x.1 (f i))

lemma insertSlots_selected {m n:ℕ} (f:Fin n→FreeIndex m) (hf:Function.Injective f)
    (p:SplitRest f × (Fin n→ℝ)) (i:Fin n) :
    (insertSlots f p).1 (f i)=p.2 i := by
  change (if h:∃ j,f j=f i then p.2 (Classical.choose h) else p.1.1 ⟨f i,h⟩)=p.2 i
  have h : ∃ j,f j=f i := ⟨i,rfl⟩
  rw [dite_eq_left h]
  exact congrArg p.2 (hf (Classical.choose_spec h))

lemma insertSlots_rest {m n:ℕ} (f:Fin n→FreeIndex m) (p:SplitRest f × (Fin n→ℝ))
    (k:{k:FreeIndex m // k∉Set.range f}) :
    (insertSlots f p).1 k.val=p.1.1 k := by
  change (if h:∃ j,f j=k.val then p.2 (Classical.choose h) else p.1.1 ⟨k.val,h⟩)=p.1.1 k
  rw [dite_eq_right (show ¬∃ j,f j=k.val from k.property)]

lemma insertSlots_split {m n:ℕ} (f:Fin n→FreeIndex m) (x:ChartAmbient m) :
    insertSlots f (splitSlots f x)=x := by
  apply Prod.ext
  · funext k
    unfold insertSlots splitSlots
    dsimp
    split
    · rename_i h
      rw [Classical.choose_spec h]
    · rfl
  · rfl

theorem insertSlots_smooth {m n:ℕ} (f:Fin n→FreeIndex m) :
    ContDiff ℝ 1 (insertSlots f) := by
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro k
    split
    · exact (contDiff_apply ℝ (fun _ : Fin n=>ℝ) _).comp contDiff_snd
    · exact (contDiff_apply ℝ (fun _ : {k:FreeIndex m // k∉Set.range f}=>ℝ) _).comp
        (contDiff_fst.comp contDiff_fst)
  · exact contDiff_snd.comp contDiff_fst

theorem splitSlots_smooth {m n:ℕ} (f:Fin n→FreeIndex m) :
    ContDiff ℝ 1 (splitSlots f) := by
  apply ContDiff.prodMk
  · apply ContDiff.prodMk
    · apply contDiff_pi.mpr
      intro k
      exact (contDiff_apply ℝ (fun _ : FreeIndex m=>ℝ) _).comp contDiff_fst
    · exact contDiff_snd
  · apply contDiff_pi.mpr
    intro i
    exact (contDiff_apply ℝ (fun _ : FreeIndex m=>ℝ) _).comp contDiff_fst

end
end MF01.General
