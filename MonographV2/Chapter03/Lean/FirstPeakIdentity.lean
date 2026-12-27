import FirstPeakWitness
import SixthRatJetLiteral

/-! A direct identity over the integers, with no specialization of G. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Integer
open MultiplicationBudget.BReflection.TransferBase64 MF25.ReflectionSixthPacket.RatJet
set_option maxHeartbeats 40000000
set_option maxRecDepth 120000

theorem identity : collect 8 (blocks bundle)=[(13*64^7,leadCoeff)] := by decide +kernel

theorem excluded {K : Type} [Field K] [CharZero K] (x : ℕ → K)
    (nonzero : x 7≠0) (h : zeroProduct x bundle) : False := by
  have e := ideal x h identity
  rw [evalMKey_single x 13 (by decide) 43 0 7 (by decide)] at e
  have u : (leadCoeff:K)≠0 := Int.cast_ne_zero.mpr (by decide +kernel)
  exact mul_ne_zero u (pow_ne_zero 13 nonzero) e

#print axioms identity
#print axioms excluded
end MultiplicationBudget.BReflection.GeometricMass.Peak.Integer
