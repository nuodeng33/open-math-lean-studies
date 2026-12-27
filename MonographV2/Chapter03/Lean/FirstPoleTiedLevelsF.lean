import FirstPoleTiedWeightTables
import FirstPoleTiedQSystem

/-! Weights and lower bounds on every term of the es equations. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 42000000

def esW : Fin 11 → ℕ := ![1,1,1,1,1,0,2,1,3,5,2]
def esL : Fin 11 → ℕ := ![1,1,1,1,2,3,5,3,4,6,4]
def esIdx : Fin 10 → Fin 11 := ![2,6,8,9,10,4,0,1,3,7]
def esFixed : Fin 11 → ℕ := ![0,0,0,0,0,1,0,0,0,0,0]
def esRows (j : Fin 11) := sideTable j
def esInitial (j : Fin 7) := lowest esW (esL (lastRow j)) (esRows (lastRow j))

theorem esPositive : ∀ i,0<esW (esIdx i) := by decide +kernel
theorem esCover : ∀ i,0<esW i → ∃ j,esIdx j=i := by decide +kernel
#print axioms esPositive
#print axioms esCover

theorem esLeast (j : Fin 11) : atLeast esW (esL j) (esRows j)=true := by
  fin_cases j <;> decide +kernel

#print axioms esLeast
end
end MultiplicationBudget.BReflection.Balanced.Blowup
