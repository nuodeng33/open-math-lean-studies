import FirstPoleTiedQCore
import FirstPoleTiedEndSlots
import FirstPoleTiedTerminalLevels

/-! Integral coefficient comparison after the three row operations and the reciprocal substitution. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 108000
set_option maxHeartbeats 78000000

theorem lower5 : endReady (reducedList topTable 5)=true := by decide +kernel
theorem agree5 : agrees ((reducedList topTable 5).map endTerm)
    (liftEnd 5 endRows)=true := by decide +kernel
#print axioms lower5
#print axioms agree5
end
end MultiplicationBudget.BReflection.Balanced.Blowup
