import FirstPoleTiedCentralRows

/-! Normalize the eighteen entries unchanged by the two triangular row operations. -/
namespace MultiplicationBudget.BReflection.Balanced.Compensated
noncomputable section
set_option maxRecDepth 96000
set_option maxHeartbeats 56000000

open Sparse

theorem rawI0 : rawPart 0 0=I0 := by decide +kernel
theorem rawI1 : rawPart 0 1=I1 := by decide +kernel
theorem rawI2 : rawPart 0 2=I2 := by decide +kernel
theorem rawI3 : rawPart 0 3=I3 := by decide +kernel
theorem rawI4 : rawPart 0 4=I4 := by decide +kernel
theorem rawI5 : rawPart 0 5=I5 := by decide +kernel
theorem rawI8 : rawPart 0 8=I8 := by decide +kernel
theorem rawI9 : rawPart 0 9=I9 := by decide +kernel
theorem rawI10 : rawPart 0 10=I10 := by decide +kernel
theorem rawJ0 : rawPart 1 0=J0 := by decide +kernel
theorem rawJ1 : rawPart 1 1=J1 := by decide +kernel
theorem rawJ2 : rawPart 1 2=J2 := by decide +kernel
theorem rawJ3 : rawPart 1 3=J3 := by decide +kernel
theorem rawJ4 : rawPart 1 4=J4 := by decide +kernel
theorem rawJ5 : rawPart 1 5=J5 := by decide +kernel
theorem rawJ8 : rawPart 1 8=J8 := by decide +kernel
theorem rawJ9 : rawPart 1 9=J9 := by decide +kernel
theorem rawJ10 : rawPart 1 10=J10 := by decide +kernel

#print axioms rawI0
#print axioms rawI1
#print axioms rawI2
#print axioms rawI3
#print axioms rawI4
#print axioms rawI5
#print axioms rawI8
#print axioms rawI9
#print axioms rawI10
#print axioms rawJ0
#print axioms rawJ1
#print axioms rawJ2
#print axioms rawJ3
#print axioms rawJ4
#print axioms rawJ5
#print axioms rawJ8
#print axioms rawJ9
#print axioms rawJ10
end
end MultiplicationBudget.BReflection.Balanced.Compensated
