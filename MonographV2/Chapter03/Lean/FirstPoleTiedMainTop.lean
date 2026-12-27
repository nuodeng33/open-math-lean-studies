import FirstPoleTiedRowOps
import FirstPoleTiedCompress
import FirstPoleTiedEmit
import NW019S.Prepare

/-! Comparison with all original coordinates of main. The raw words are taken directly from the proof input. -/
namespace MultiplicationBudget.BReflection.Balanced.Central
noncomputable section
set_option maxRecDepth 130000
set_option maxHeartbeats 90000000

open Ninth (chartVal)

def mainSlot : Fin 11 → Fin (10+2) := ![1,5,2,4,6,3,8,7,11,9,10]
def mainPolys := triangular true (rows false false)
def mainOriginal := readAt (TransferWide.unpackSPoly 2502) TransferWide.System019.orig

theorem mainCheck0 : compareRows mainSlot (mainPolys 0) (mainOriginal 0)=true := by
  decide +kernel
theorem mainCheck1 : compareRows mainSlot (mainPolys 1) (mainOriginal 1)=true := by
  decide +kernel
theorem mainCheck2 : compareRows mainSlot (mainPolys 2) (mainOriginal 2)=true := by
  decide +kernel
theorem mainCheck3 : compareRows mainSlot (mainPolys 3) (mainOriginal 3)=true := by
  decide +kernel
theorem mainCheck4 : compareRows mainSlot (mainPolys 4) (mainOriginal 4)=true := by
  decide +kernel
theorem mainCheck5 : compareRows mainSlot (mainPolys 5) (mainOriginal 5)=true := by
  decide +kernel
theorem mainCheck6 : compareRows mainSlot (mainPolys 6) (mainOriginal 6)=true := by
  decide +kernel

#print axioms mainCheck0
#print axioms mainCheck1
#print axioms mainCheck2
#print axioms mainCheck3
#print axioms mainCheck4
#print axioms mainCheck5
#print axioms mainCheck6
end
end MultiplicationBudget.BReflection.Balanced.Central
