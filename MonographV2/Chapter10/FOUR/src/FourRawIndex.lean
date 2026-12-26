import FreeNormalized
import FourCenterComplete
open Set SignBudget.Pencil
open MF01.General
namespace MF01.FourBoundary
noncomputable section

def freeSlots : Fin 46 → Fin 54 :=
  ![53,0,6,13,19,12,18,24,25,26,30,31,32,36,37,38,39,42,43,44,45,52,48,49,50,51,
    2,3,4,5,8,9,10,11,15,16,17,21,22,23,28,29,34,35,41,47]

theorem freeSlots_not_pivot (i : Fin 46) : ¬ isPivot 4 (freeSlots i) := by
  fin_cases i <;> decide

def slotIndex (i : Fin 46) : FreeIndex 4 := ⟨freeSlots i,freeSlots_not_pivot i⟩

theorem slotIndex_inj : Function.Injective slotIndex := by
  intro i j h
  have hh := congrArg Subtype.val h
  have hinj : Function.Injective freeSlots := by decide
  exact hinj hh

theorem slotIndex_surj : Function.Surjective slotIndex := by
  have h : ∀ k : Fin 54, ¬ isPivot 4 k → ∃ i : Fin 46, freeSlots i=k := by decide
  intro k
  obtain ⟨i,hi⟩ := h k.val k.property
  exact ⟨i,Subtype.ext hi⟩

def slotEquiv : Fin 46 ≃ FreeIndex 4 :=
  Equiv.ofBijective slotIndex ⟨slotIndex_inj,slotIndex_surj⟩
theorem slotEquiv_zero : slotEquiv 0=freeReadoutIndex 4 := rfl
#print axioms slotEquiv
end
end MF01.FourBoundary
