import FirstPoleTiedTerminalLow
import FirstPoleTiedTerminalHigh
import FirstPoleTiedTerminalLast
import FirstPoleTiedWeightTables
import FirstPoleTiedFrameWeights

/-! The nine initial forms with the scale chosen in a fixed order. The t and u slots have weight zero. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 52000000

def endData : Fin 9 → Codes := ![endData0,endData1,endData2,endData3,endData4,endData5,endData6,endData7,endData8]
def endRows (j : Fin 9) := (endData j).map decode
def endW : Fin 11 → ℕ := ![1,1,1,3,3,2,0,0,3,6,6]
def endL : Fin 9 → ℕ := ![2,2,6,6,1,3,3,3,6]
def endIdx : Fin 9 → Fin 11 := ![0,1,2,3,4,5,8,9,10]
def endFixed : Fin 11 → ℕ := ![0,0,0,0,0,0,1,0,0,0,0]
def endInitial (j : Fin 9) := lowest endW (endL j) (endRows j)
def dropU (i : Fin 11) := decide (i=7)

theorem endPositive : ∀ i,0<endW (endIdx i) := by decide +kernel
theorem endCover : ∀ i,0<endW i → ∃ j,endIdx j=i := by decide +kernel

theorem endLeast (j : Fin 9) : atLeast endW (endL j) (endRows j)=true := by
  fin_cases j <;> decide +kernel
theorem endFree (j : Fin 9) : avoids dropU (endRows j)=true := by
  fin_cases j <;> decide +kernel

#print axioms endPositive
#print axioms endCover
#print axioms endLeast
#print axioms endFree
end
end MultiplicationBudget.BReflection.Balanced.Blowup
