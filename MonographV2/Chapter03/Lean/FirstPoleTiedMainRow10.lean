import FirstPoleTiedMainTop

/-! The ten variable indices are distinct. Use their explicit permutation when collecting the last row. -/
namespace MultiplicationBudget.BReflection.Balanced.Central
noncomputable section
set_option maxRecDepth 130000
set_option maxHeartbeats 100000000

open Ninth (encode31 coeff31 scaledArchive)

def originalOrder : Fin 10 → Fin 11 := ![2,5,3,1,4,7,6,9,10,8]

theorem main_exp (e : Fin 11 → ℕ) (i : Fin 10) :
    freeExp mainSlot e i=e (originalOrder i) := by
  have h : ∀ k : Fin 10,
      Finset.univ.filter (fun j => mainSlot j=k.succ.succ)={originalOrder k} := by decide +kernel
  rw [freeExp,slotExp,h,Finset.sum_singleton]

def mainKey (t : Term) : List (ℕ × ℕ) :=
  if coeff31 t.c≠0 then [(t.e 2+32*(t.e 5+32*(t.e 3+32*(t.e 1+32*(t.e 4+32*(t.e 7+32*(t.e 6+32*(t.e 9+32*(t.e 10+32*(t.e 8+32*(0)))))))))),coeff31 t.c)] else []

def mainOK (t : Term) := decide (t.e 2<32 ∧ t.e 5<32 ∧ t.e 3<32 ∧ t.e 1<32 ∧ t.e 4<32 ∧ t.e 7<32 ∧ t.e 6<32 ∧ t.e 9<32 ∧ t.e 10<32 ∧ t.e 8<32)

theorem mainTerm : packedTerm mainSlot=mainKey := by
  funext t
  have h : slotExp mainSlot t.e 0=0 := by
    have he : Finset.univ.filter (fun j => mainSlot j=0)=∅ := by decide +kernel
    rw [slotExp,he,Finset.sum_empty]
  have f : freeExp mainSlot t.e=t.e ∘ originalOrder := funext (main_exp _)
  simp only [packedTerm,h,true_and,f]
  rfl

theorem mainDigit {l : List Term} (h : l.all mainOK=true) : digitCheck mainSlot l=true := by
  apply List.all_eq_true.mpr
  intro t ht
  have a := List.all_eq_true.mp h t ht
  rw [mainOK,decide_eq_true_eq] at a
  apply decide_eq_true
  intro i
  rw [main_exp]
  fin_cases i
  · exact a.1
  · exact a.2.1
  · exact a.2.2.1
  · exact a.2.2.2.1
  · exact a.2.2.2.2.1
  · exact a.2.2.2.2.2.1
  · exact a.2.2.2.2.2.2.1
  · exact a.2.2.2.2.2.2.2.1
  · exact a.2.2.2.2.2.2.2.2.1
  · exact a.2.2.2.2.2.2.2.2.2

theorem mainCheck10 : compareRows mainSlot (mainPolys 10) (mainOriginal 10)=true := by
  rw [compareRows,Bool.and_eq_true]
  constructor
  · apply mainDigit
    decide +kernel
  · rw [packedRow,mainTerm]
    decide +kernel

#print axioms main_exp
#print axioms mainTerm
#print axioms mainDigit
#print axioms mainCheck10
end
end MultiplicationBudget.BReflection.Balanced.Central
