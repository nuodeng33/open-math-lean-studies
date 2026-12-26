import FourRawOutput
open Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler MF01.General
namespace MF01.FourBoundary
noncomputable section
set_option maxHeartbeats 2500000

def rawVector (x : Flat) : RawWeights 4 :=
  ![x.val 1,1,x.val 26,x.val 27,x.val 28,x.val 29,x.val 2,1,x.val 30,x.val 31,x.val 32,x.val 33,x.val 5,x.val 3,1,x.val 34,x.val 35,x.val 36,x.val 6,x.val 4,1,x.val 37,x.val 38,x.val 39,x.val 7,x.val 8,x.val 9,1,x.val 40,x.val 41,x.val 10,x.val 11,x.val 12,1,x.val 42,x.val 43,x.val 13,x.val 14,x.val 15,x.val 16,1,x.val 44,x.val 17,x.val 18,x.val 19,x.val 20,1,x.val 45,x.val 22,x.val 23,x.val 24,x.val 25,x.val 21,x.val 0]

theorem free_flat_slot (x : Flat) (i : Fin 46) :
    freeToRaw 4 (freeFlatHomeo.symm x) (slotEquiv i).val=x.val i := by
  simp [freeToRaw,(slotEquiv i).property,freeFlatHomeo]

theorem rawVector_eq (x : Flat) :
    freeToRaw 4 (freeFlatHomeo.symm x)=rawVector x := by
  funext i
  fin_cases i
  · exact free_flat_slot x 1
  · simp [freeToRaw,isPivot,width,rawVector]
  · exact free_flat_slot x 26
  · exact free_flat_slot x 27
  · exact free_flat_slot x 28
  · exact free_flat_slot x 29
  · exact free_flat_slot x 2
  · simp [freeToRaw,isPivot,width,rawVector]
  · exact free_flat_slot x 30
  · exact free_flat_slot x 31
  · exact free_flat_slot x 32
  · exact free_flat_slot x 33
  · exact free_flat_slot x 5
  · exact free_flat_slot x 3
  · simp [freeToRaw,isPivot,width,rawVector]
  · exact free_flat_slot x 34
  · exact free_flat_slot x 35
  · exact free_flat_slot x 36
  · exact free_flat_slot x 6
  · exact free_flat_slot x 4
  · simp [freeToRaw,isPivot,width,rawVector]
  · exact free_flat_slot x 37
  · exact free_flat_slot x 38
  · exact free_flat_slot x 39
  · exact free_flat_slot x 7
  · exact free_flat_slot x 8
  · exact free_flat_slot x 9
  · simp [freeToRaw,isPivot,width,rawVector]
  · exact free_flat_slot x 40
  · exact free_flat_slot x 41
  · exact free_flat_slot x 10
  · exact free_flat_slot x 11
  · exact free_flat_slot x 12
  · simp [freeToRaw,isPivot,width,rawVector]
  · exact free_flat_slot x 42
  · exact free_flat_slot x 43
  · exact free_flat_slot x 13
  · exact free_flat_slot x 14
  · exact free_flat_slot x 15
  · exact free_flat_slot x 16
  · simp [freeToRaw,isPivot,width,rawVector]
  · exact free_flat_slot x 44
  · exact free_flat_slot x 17
  · exact free_flat_slot x 18
  · exact free_flat_slot x 19
  · exact free_flat_slot x 20
  · simp [freeToRaw,isPivot,width,rawVector]
  · exact free_flat_slot x 45
  · exact free_flat_slot x 22
  · exact free_flat_slot x 23
  · exact free_flat_slot x 24
  · exact free_flat_slot x 25
  · exact free_flat_slot x 21
  · exact free_flat_slot x 0

#print axioms rawVector_eq
end
end MF01.FourBoundary
