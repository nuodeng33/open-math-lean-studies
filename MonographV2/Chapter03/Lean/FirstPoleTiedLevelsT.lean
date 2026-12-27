import FirstPoleTiedWeightTables
import FirstPoleTiedQSystem

/-! Weights and lower bounds on every term of the cubic equations. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 42000000

def cubicW : Fin 11 → ℕ := ![1,1,3,1,1,0,6,1,9,13,4]
def cubicL : Fin 7 → ℕ := ![4,9,13,7,12,14,10]
def cubicIdx : Fin 5 → Fin 11 := ![2,6,8,9,10]
def cubicFixed : Fin 11 → ℕ := ![0,0,0,0,1,1,0,0,0,0,0]
def cubicRows (j : Fin 7) := sideTable (lastRow j)
def cubicInitial (j : Fin 7) := lowest cubicW (cubicL j) (cubicRows j)

theorem cubicLeast (j : Fin 7) : atLeast cubicW (cubicL j) (cubicRows j)=true := by
  fin_cases j <;> decide +kernel

#print axioms cubicLeast
end
end MultiplicationBudget.BReflection.Balanced.Blowup
