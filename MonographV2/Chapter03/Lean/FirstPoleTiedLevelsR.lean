import FirstPoleTiedWeightTables
import FirstPoleTiedQCore

/-! Weights and lower bounds on every term of the bxr equations. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 42000000

def bxrW : Fin 11 → ℕ := ![3,4,1,0,0,0,2,0,3,2,0]
def bxrL : Fin 7 → ℕ := ![2,4,3,2,5,4,3]
def bxrIdx : Fin 6 → Fin 11 := ![0,1,2,6,8,9]
def bxrFixed : Fin 11 → ℕ := ![0,0,0,11,14,1,0,0,0,0,5]
def bxrRows (j : Fin 7) := topTable (lastRow j)
def bxrInitial (j : Fin 7) := lowest bxrW (bxrL j) (bxrRows j)

theorem bxrPositive : ∀ i,0<bxrW (bxrIdx i) := by decide +kernel
theorem bxrCover : ∀ i,0<bxrW i → ∃ j,bxrIdx j=i := by decide +kernel
#print axioms bxrPositive
#print axioms bxrCover

theorem bxrLeast (j : Fin 7) : atLeast bxrW (bxrL j) (bxrRows j)=true := by
  fin_cases j <;> decide +kernel

#print axioms bxrLeast
end
end MultiplicationBudget.BReflection.Balanced.Blowup
