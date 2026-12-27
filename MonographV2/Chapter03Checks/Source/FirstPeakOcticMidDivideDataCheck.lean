import FirstPeakOcticMidDivideData

/-! All high coefficients of the monic products agree with the given dividends. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 85000

theorem div3 : check 0 12 Y D Q=true := by decide +kernel
theorem div4 : check 0 8 Q B H=true := by decide +kernel

#print axioms div3
#print axioms div4
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
