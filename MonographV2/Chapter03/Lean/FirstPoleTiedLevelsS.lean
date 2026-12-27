import FirstPoleTiedWeightTables
import FirstPoleTiedQCore

/-! Weights and lower bounds on every term of the bxs equations. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 42000000

def bxsW : Fin 11 → ℕ := ![4,1,1,0,0,0,2,0,3,0,1]
def bxsL : Fin 7 → ℕ := ![1,3,4,2,4,4,3]
def bxsIdx : Fin 6 → Fin 11 := ![0,1,2,6,8,10]
def bxsFixed : Fin 11 → ℕ := ![0,0,0,14,11,1,0,0,0,5,0]
def bxsRows (j : Fin 7) := topTable (lastRow j)
def bxsInitial (j : Fin 7) := lowest bxsW (bxsL j) (bxsRows j)

theorem bxsPositive : ∀ i,0<bxsW (bxsIdx i) := by decide +kernel
theorem bxsCover : ∀ i,0<bxsW i → ∃ j,bxsIdx j=i := by decide +kernel
#print axioms bxsPositive
#print axioms bxsCover

theorem bxsLeast (j : Fin 7) : atLeast bxsW (bxsL j) (bxsRows j)=true := by
  fin_cases j <;> decide +kernel

#print axioms bxsLeast
end
end MultiplicationBudget.BReflection.Balanced.Blowup
