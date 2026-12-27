import FirstPoleTiedQCore
import FirstPoleTiedEndSlots
import FirstPoleTiedTerminalLevels

/-! Integral coefficient comparison after the three row operations and the reciprocal substitution. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 108000
set_option maxHeartbeats 78000000

theorem lower7 : endReady (reducedList topTable 7)=true := by decide +kernel
theorem agree7 : agrees ((reducedList topTable 7).map endTerm)
    (liftEnd 7 endRows)=true := by decide +kernel
#print axioms lower7
#print axioms agree7
end
end MultiplicationBudget.BReflection.Balanced.Blowup
