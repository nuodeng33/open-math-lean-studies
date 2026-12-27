import FirstPoleFilter
import FirstPoleTest
import FirstPolePacket

/-! Pull the packet criterion back to the physical pencil. This identifies
the geometric subset used in the valuation calculation without adjoining
a root to the original function field. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Ideal Semilinear MF25.BGenericSquare MultiplicationBudget.StagesB
open MF25.ReflectionSixthPacket.Chart
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 22000

section
variable {A Γ : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    (K L Ω : Type) [Field K] [Field L] [Field Ω]
    [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra K Ω] [IsAlgClosed Ω]
    [LinearOrderedCommGroupWithZero Γ]
    (ν : Valuation Ω Γ)
    (bound : ∀ a : A, ν (algebraMap K Ω (algebraMap A K a)) ≤ 1) (p : Ideal A) [p.IsPrime]
    (base : ∀ a : A, a ∈ p ↔ ν (algebraMap K Ω (algebraMap A K a)) < 1)
local notation "B" => integralClosure A L

include bound base in
theorem selected_base [Fintype (p.primesOver B)] (hn : p ≠ ⊥)
    (U : (L →ₐ[K] Ω) → Prop) (W : p.primesOver B → Prop) [DecidablePred W]
    (descend : ∀ (σ : L →ₐ[K] Ω) (q : p.primesOver B),
      (∀ x : L, ν (σ x) ≤ 1 ↔ regular q.val x) → (U σ ↔ W q)) :
    Nat.card {σ : L →ₐ[K] Ω // U σ} =
      ∑ q ∈ Finset.univ.filter W, q.val.ramificationIdx A * q.val.inertiaDeg A := by
  let : Algebra A Ω := ((algebraMap K Ω).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact selected_count K L Ω ν bound p base hn U W descend
end

variable {Ω Γ : Type} [Field Ω] [CharZero Ω] [Algebra PencilField Ω]
    [LinearOrderedCommGroupWithZero Γ] (ν : Valuation Ω Γ)

theorem packet_readout [IsAlgClosed Ω] (σ : FirstEmb Ω) :
    packet ν (original Ω σ) ↔
      entryTest (fun x => ν (σ x) < 1) sourceLabel sourceRows := by
  unfold packet
  rw [←label_image σ, ←rows_image σ, packet_test]
  exact entryTest_map (fun x => ν (σ x) < 1) (fun x => ν x < 1)
    (firstMap σ) (fun _ => Iff.rfl) sourceLabel sourceRows

variable [IsAlgClosed Ω] in
theorem packet_emb_count :
    Nat.card (PacketSolutions ν) =
      Nat.card {σ : FirstEmb Ω // entryTest (fun x => ν (σ x) < 1) sourceLabel sourceRows} := by
  apply Nat.card_congr
  refine ((Equiv.subtypeEquiv (originalEquiv Ω) ?_).trans (packetEquiv ν)).symm
  exact fun σ => (packet_readout ν σ).symm

#print axioms selected_base
#print axioms packet_readout
#print axioms packet_emb_count
end
end MultiplicationBudget.BReflection.GeometricMass
