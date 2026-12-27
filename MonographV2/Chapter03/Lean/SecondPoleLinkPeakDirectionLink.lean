import SecondPoleLinkPeakDirectionUnstamp
import SecondPoleLinkPeakDirectionLeadingData

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 9600000
set_option maxRecDepth 62000
set_option exponentiation.threshold 2048

open MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
variable {K : Type} [Field K] [CharZero K]
local instance : Algebra ℚ (DualNumber K) := secondDualRatAlgebra _
local notation "φ" => algebraMap K (DualNumber K)
local notation "ε" => (DualNumber.eps : DualNumber K)

theorem restricted {y : K} {v : RowInput K} (h : Tenth.Witness y v) (ha : v.a=1) (i : Fin 11) :
    evalR 42 (coords y v) (equations i)=0 := by
  have z := lifted_witness h ha
  have u := unstamp _ (show lift y v 0^(1+1)=0 from DualNumber.eps_pow_two) z i
  change ε^order i*evalR 42 (rat φ ∘ coords y v) (equations i)=0 at u
  rw [←evalR_naturality] at u
  exact read_direction i u

/-- A nonzero measured direction remains nonzero after the invertible
column operation removing the target component of the ninth slot. -/
theorem from_leading (h : leadingPoint K) :
    ∃ z : ℕ→K, (∀ i, evalR 42 z (equations i)=0) ∧ (z 7≠0 ∨ z 8≠0 ∨ z 9≠0) := by
  obtain ⟨y,v,hv,ha,n⟩ := h
  exact ⟨coords y v,restricted hv ha,live_coordinates n⟩

#print axioms restricted
#print axioms from_leading
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional


