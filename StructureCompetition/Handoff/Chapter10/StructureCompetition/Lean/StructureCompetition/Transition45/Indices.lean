module

public import StructureCompetition.Transition45.WallRows

/-! Indices of the 39 active slots, the six free coordinates and the four distinguished cubic directions. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

def slot (i : Fin 39) : Fin 45 := ⟨if i.val = 0 then 3 else i.val+4,by split <;> omega⟩
def freeSlot (i : Fin 6) : Fin 45 :=
  ⟨if i.val < 3 then i.val else if i.val = 3 then 4 else i.val+39,by split_ifs <;> omega⟩
def cubicSlot (i : Fin 4) : Fin 39 :=
  ⟨if i.val = 0 then 0 else 4*i.val-1,by split <;> omega⟩
def otherSlot (i : Fin 35) : Fin 39 :=
  ⟨i.val + if i.val < 2 then 1 else if i.val < 5 then 2 else if i.val < 8 then 3 else 4,
    by split_ifs <;> omega⟩

theorem cubic_slot (i : Fin 4) : (slot (cubicSlot i)).val = 4*i.val + 3 := by
  simp only [slot,cubicSlot]
  split_ifs <;> omega

theorem ambient_slots : Function.Bijective (Sum.elim freeSlot slot) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp⟩
  rintro (i|i) (j|j) he <;>
    simp only [Sum.elim_inl,Sum.elim_inr,slot,freeSlot,Fin.mk.injEq] at he <;>
    simp only [Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] <;> split_ifs at he <;> omega

theorem active_slots : Function.Bijective (Sum.elim otherSlot cubicSlot) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp⟩
  rintro (i|i) (j|j) he <;>
    simp only [Sum.elim_inl,Sum.elim_inr,otherSlot,cubicSlot,Fin.mk.injEq] at he <;>
    simp only [Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] <;> split_ifs at he <;> omega

end
end StructureCompetition.Transition45
