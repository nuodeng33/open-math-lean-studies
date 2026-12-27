import FirstPoleTiedQCore
import FirstPoleTiedEndSlots
import FirstPoleTiedTerminalLevels

/-! Integral coefficient comparison after the three row operations and the reciprocal substitution. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 108000
set_option maxHeartbeats 78000000

theorem lower8 : endReady (reducedList topTable 8)=true := by decide +kernel
theorem agree8 : agrees ((reducedList topTable 8).map endTerm)
    (liftEnd 8 endRows)=true := by decide +kernel
#print axioms lower8
#print axioms agree8
end
end MultiplicationBudget.BReflection.Balanced.Blowup
