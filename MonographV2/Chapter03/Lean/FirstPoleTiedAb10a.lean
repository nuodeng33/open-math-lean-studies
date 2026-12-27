import FirstPoleTiedRowOps
import FirstPoleTiedCompress
import FirstPoleTiedEmit
import BReflection.TransferResidueConsumer
import CF000.Final

/-! Comparison with all original coordinates of ab10. The raw words are taken directly from the proof input. -/
namespace MultiplicationBudget.BReflection.Balanced.Central
noncomputable section
set_option maxRecDepth 130000
set_option maxHeartbeats 90000000

open Ninth (chartVal)

def ab10Slot : Fin 11 → Fin (9+2) := ![1,2,3,4,5,6,7,1,8,9,10]
def ab10Polys := triangular false (rows true false)
def ab10Original := readAt (unpackSPoly 2502) System000.orig

theorem ab10Check0 : compareRows ab10Slot (ab10Polys 0) (ab10Original 0)=true := by
  decide +kernel
theorem ab10Check1 : compareRows ab10Slot (ab10Polys 1) (ab10Original 1)=true := by
  decide +kernel
theorem ab10Check2 : compareRows ab10Slot (ab10Polys 2) (ab10Original 2)=true := by
  decide +kernel
theorem ab10Check3 : compareRows ab10Slot (ab10Polys 3) (ab10Original 3)=true := by
  decide +kernel
theorem ab10Check4 : compareRows ab10Slot (ab10Polys 4) (ab10Original 4)=true := by
  decide +kernel
theorem ab10Check5 : compareRows ab10Slot (ab10Polys 5) (ab10Original 5)=true := by
  decide +kernel
theorem ab10Check6 : compareRows ab10Slot (ab10Polys 6) (ab10Original 6)=true := by
  decide +kernel

#print axioms ab10Check0
#print axioms ab10Check1
#print axioms ab10Check2
#print axioms ab10Check3
#print axioms ab10Check4
#print axioms ab10Check5
#print axioms ab10Check6
end
end MultiplicationBudget.BReflection.Balanced.Central
