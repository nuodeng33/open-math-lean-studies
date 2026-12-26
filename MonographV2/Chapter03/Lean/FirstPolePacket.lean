import FirstPoleCenter
import Mathlib.Logic.Equiv.Sum
import Mathlib.SetTheory.Cardinal.Finite

/-! Separate the sixth packet before taking parity. The residual set
in this equality consists of genuine solutions outside that packet. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Semilinear Polynomial MF25.BGenericSquare BRowBridge MultiplicationBudget.StagesB
open MF25.ReflectionSixthPacket.Chart
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000

variable {Ω Γ : Type} [Field Ω] [CharZero Ω] [Algebra PencilField Ω]
    [LinearOrderedCommGroupWithZero Γ] (ν : Valuation Ω Γ)

abbrev PacketSolutions := Originals
  (MF25.ReflectionSixthPacket.Chart.physical (NormalB.target (target Ω dst₁)) (center ν)
    (target Ω dst₁ 29)) (target Ω dst₁ 29)

abbrev Residual := {x : AffineB.Fiber (target Ω dst₁) // escapes ν x ∧ ¬packet ν x}

def packetEquiv : {x : AffineB.Fiber (target Ω dst₁) // packet ν x} ≃ PacketSolutions ν :=
  sourceEquiv (center ν) (target Ω dst₁ 29)
    ((target_independent Ω dst₁).ne_zero 29) _

variable {ν} (hc : CenteredAtZero ν)
include hc in
theorem partition :
    Nonempty ((PacketSolutions ν ⊕ Residual ν) ≃
      {x : AffineB.Fiber (target Ω dst₁) // escapes ν x}) := by
  classical
  let split := Equiv.sumCompl (fun x : Subtype (escapes ν) => packet ν x.val)
  let e := Equiv.subtypeSubtypeEquivSubtype (p:=escapes ν) (q:=packet ν)
    (fun {x} => packet_escapes hc x)
  let f := Equiv.subtypeSubtypeEquivSubtypeInter (escapes ν) (fun x => ¬ packet ν x)
  exact ⟨(Equiv.sumCongr (e.trans (packetEquiv ν)).symm f.symm).trans split⟩

variable [IsAlgClosed Ω]
include hc in
theorem geometric_partition :
    Nat.card {σ : FirstEmb Ω // ¬∀ j, ν (σ (physical src₁ j)) ≤ 1} =
      Nat.card (PacketSolutions ν) + Nat.card (Residual ν) := by
  obtain ⟨e⟩ := escape_equiv (ν:=ν)
  obtain ⟨f⟩ := partition hc
  have := (AffineB.generic_fibers (target_independent Ω dst₁)).1
  have : Finite (PacketSolutions ν) := Finite.of_equiv _ (packetEquiv ν)
  exact (Nat.card_congr (e.trans f.symm)).trans Nat.card_sum

#print axioms partition
#print axioms geometric_partition
end
end MultiplicationBudget.BReflection.GeometricMass
