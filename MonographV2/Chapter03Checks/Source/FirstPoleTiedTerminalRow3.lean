import FirstPoleTiedQCore
import FirstPoleTiedEndSlots
import FirstPoleTiedTerminalLevels

/-! Integral coefficient comparison after the three row operations and the reciprocal substitution. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 108000
set_option maxHeartbeats 78000000

theorem lower6 : endReady (reducedList topTable 6)=true := by decide +kernel
theorem agree6 : agrees ((reducedList topTable 6).map endTerm)
    (liftEnd 6 endRows)=true := by decide +kernel
#print axioms lower6
#print axioms agree6
end
end MultiplicationBudget.BReflection.Balanced.Blowup
