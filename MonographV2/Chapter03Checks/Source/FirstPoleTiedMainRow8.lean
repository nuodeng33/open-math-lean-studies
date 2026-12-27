import FirstPoleTiedMainTop

/-! Comparison with all original coordinates of main. The raw words are taken directly from the proof input. -/
namespace MultiplicationBudget.BReflection.Balanced.Central
noncomputable section
set_option maxRecDepth 130000
set_option maxHeartbeats 90000000

theorem mainCheck8 : compareRows mainSlot (mainPolys 8) (mainOriginal 8)=true := by
  decide +kernel

#print axioms mainCheck8
end
end MultiplicationBudget.BReflection.Balanced.Central
