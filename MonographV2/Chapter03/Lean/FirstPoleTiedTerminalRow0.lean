import FirstPoleTiedQCore
import FirstPoleTiedEndSlots
import FirstPoleTiedTerminalLevels

/-! Integral coefficient comparison after the three row operations and the reciprocal substitution. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 108000
set_option maxHeartbeats 78000000

theorem lower0 : endReady (reducedList topTable 0)=true := by decide +kernel
theorem agree0 : agrees ((reducedList topTable 0).map endTerm)
    (liftEnd 0 endRows)=true := by decide +kernel
#print axioms lower0
#print axioms agree0

theorem lower1 : endReady (reducedList topTable 1)=true := by decide +kernel
theorem agree1 : agrees ((reducedList topTable 1).map endTerm)
    (liftEnd 1 endRows)=true := by decide +kernel
#print axioms lower1
#print axioms agree1

theorem lower2 : endReady (reducedList topTable 2)=true := by decide +kernel
theorem agree2 : agrees ((reducedList topTable 2).map endTerm)
    (liftEnd 2 endRows)=true := by decide +kernel
#print axioms lower2
#print axioms agree2

theorem lower3 : endReady (reducedList topTable 3)=true := by decide +kernel
theorem agree3 : agrees ((reducedList topTable 3).map endTerm)
    (liftEnd 3 endRows)=true := by decide +kernel
#print axioms lower3
#print axioms agree3
end
end MultiplicationBudget.BReflection.Balanced.Blowup
