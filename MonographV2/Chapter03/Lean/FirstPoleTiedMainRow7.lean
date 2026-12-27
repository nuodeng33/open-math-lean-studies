import FirstPoleTiedMainTop

/-! Comparison with all original coordinates of main. The raw words are taken directly from the proof input. -/
namespace MultiplicationBudget.BReflection.Balanced.Central
noncomputable section
set_option maxRecDepth 130000
set_option maxHeartbeats 90000000

theorem mainCheck7 : compareRows mainSlot (mainPolys 7) (mainOriginal 7)=true := by
  decide +kernel

#print axioms mainCheck7
end
end MultiplicationBudget.BReflection.Balanced.Central
