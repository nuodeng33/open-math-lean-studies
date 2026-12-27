import FirstPoleTiedMainTop

/-! Comparison with all original coordinates of main. The raw words are taken directly from the proof input. -/
namespace MultiplicationBudget.BReflection.Balanced.Central
noncomputable section
set_option maxRecDepth 130000
set_option maxHeartbeats 90000000

theorem mainCheck10 : compareRows mainSlot (mainPolys 10) (mainOriginal 10)=true := by
  decide +kernel

#print axioms mainCheck10
end
end MultiplicationBudget.BReflection.Balanced.Central
