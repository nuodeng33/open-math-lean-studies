import FirstPoleTiedQCore
import FirstPoleTiedEndSlots
import FirstPoleTiedTerminalLevels

/-! Integral coefficient comparison after the three row operations and the reciprocal substitution. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 108000
set_option maxHeartbeats 78000000

theorem lower4 : endReady (reducedList topTable 4)=true := by decide +kernel
theorem agree4 : agrees ((reducedList topTable 4).map endTerm)
    (liftEnd 4 endRows)=true := by decide +kernel
#print axioms lower4
#print axioms agree4
end
end MultiplicationBudget.BReflection.Balanced.Blowup
