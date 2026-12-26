import FirstPolePacket
import SixthPacketOrders

/-! Rotations of the sixth packet give exactly three distinct lifts per
original point even before a calculation of the local branch count. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Semilinear Polynomial MF25.BGenericSquare MultiplicationBudget.StagesB
open MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Chart
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {Ω Γ : Type} [Field Ω] [CharZero Ω] [Algebra PencilField Ω]
    [LinearOrderedCommGroupWithZero Γ] (ν : Valuation Ω Γ)

abbrev NormalizedPacket := ChartPoints
  (MF25.ReflectionSixthPacket.Chart.physical (NormalB.target (target Ω dst₁)) (center ν)
    (target Ω dst₁ 29)) (target Ω dst₁ 29)

variable [IsAlgClosed Ω]
theorem normalized_triple :
    Nat.card (NormalizedPacket ν) = Nat.card (PacketSolutions ν) * 3 := by
  classical
  let y := target Ω dst₁
  let h := y 29
  have hn : h ≠ 0 := (target_independent Ω dst₁).ne_zero _
  let A := MF25.ReflectionSixthPacket.Chart.physical (NormalB.target y) (center ν) h
  have stable : ClosedUnderRotation A := physical_closed _ _ _ hn (center_closed ν)
  let e := liftEquiv A h hn stable
  have := (AffineB.generic_fibers (target_independent Ω dst₁)).1
  have : Finite (Originals A h) := Finite.of_equiv _ (packetEquiv ν)
  let : Fintype (Originals A h) := Fintype.ofFinite _
  have hc (x : Originals A h) : Fintype.card ↥(nthRootsFinset 3 (1/x.val.F)) = 3 := by
    rw [Fintype.card_coe]
    exact distinct_roots 3 (by decide) _ (one_div_ne_zero x.property.1)
  change Nat.card (ChartPoints A h) = Nat.card (Originals A h) * 3
  rw [←Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_sigma,Nat.card_eq_fintype_card]
  simp only [hc,Finset.sum_const,Finset.card_univ,smul_eq_mul]

theorem packet_twelve_iff :
    Nat.card (PacketSolutions ν) = 12 ↔ Nat.card (NormalizedPacket ν) = 36 := by
  rw [normalized_triple]
  omega

#print axioms normalized_triple
#print axioms packet_twelve_iff
end
end MultiplicationBudget.BReflection.GeometricMass
