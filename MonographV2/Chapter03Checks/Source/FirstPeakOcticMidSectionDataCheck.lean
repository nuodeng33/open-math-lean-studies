import FirstPeakOcticMidSectionData

/-! All high coefficients of the monic products agree with the given dividends. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 85000

theorem div0 : check 0 12 Y T M=true := by decide +kernel
theorem div1 : check 0 12 M T V=true := by decide +kernel
theorem div2 : check 0 8 T V W=true := by decide +kernel

#print axioms div0
#print axioms div1
#print axioms div2
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
