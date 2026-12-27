import FirstPoleAction
import FirstPolePencil
import FirstRank.Mass
import FirstPoleWeight

/-! Counting all other escaping points in the original extension. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Semilinear MF25.BGenericSquare StagesB
noncomputable section
set_option maxHeartbeats 780000
set_option maxRecDepth 19000

def awayPacket (q : FirstPlaces) : Prop :=
  let := pencilBaseAlgebra familyOne familyOne_injective
  (¬∀ j, regular q.val (physical src₁ j)) ∧ ¬ packetAt q

variable {Ω Γ : Type} [Field Ω] [CharZero Ω] [Algebra PencilField Ω] [IsAlgClosed Ω]
    [LinearOrderedCommGroupWithZero Γ] {ν : Valuation Ω Γ} (hc : CenteredAtZero ν)

include hc in
theorem residual_weight (i : Fintype FirstPlaces) :
    Nat.card (Residual ν) = firstWeight awayPacket i := by
  let U := fun σ : FirstEmb Ω =>
    escapes ν (original Ω σ) ∧ ¬packet ν (original Ω σ)
  let e : Subtype U ≃ Residual ν :=
    Equiv.subtypeEquiv (originalEquiv Ω) fun _ => Iff.rfl
  refine (Nat.card_congr e.symm).trans ?_
  apply first_count_by_place hc U _ i
  let := pencilAlgebra familyOne familyOne_injective
  let := pencilBaseAlgebra familyOne familyOne_injective
  dsimp only
  intro σ q hq
  have h : (fun x : PencilSource => ν (σ x) < 1) =
      inMaximal PencilSource (zeroPrime (L 31)) q := by
    funext x
    exact propext (small_iff PencilField PencilSource Ω ν (zeroPrime (L 31)) σ q hq x)
  change (escapes ν (original Ω σ) ∧ ¬packet ν (original Ω σ)) ↔ _
  rw [packet_readout, h]
  exact and_congr (not_congr (forall_congr' fun j => hq (physical src₁ j))) Iff.rfl

def firstMove : FirstPlaces → FirstPlaces := by
  let := pencilBaseAlgebra familyOne familyOne_injective
  exact onPlace (polynomialSign (L 31)) (fractionSign P31)
    (actual_base_commutes _ _ (family₁_sign_fixed _)) (fractionSign_involutive P31)
    (zeroPrime (L 31)) (polynomialSign_baseResidueFixed (L 31))

theorem packet_moved (q : FirstPlaces) : packetAt (firstMove q) ↔ packetAt q := by
  let := pencilBaseAlgebra familyOne familyOne_injective
  let p := zeroPrime (L 31)
  have hs : inMaximal PencilSource p (firstMove q) =
      fun x => inMaximal PencilSource p q (fractionSign P31 x) := by
    funext x
    exact propext (moved_small (polynomialSign (L 31)) (fractionSign P31)
      (actual_base_commutes familyOne familyOne_injective (family₁_sign_fixed _))
      (fractionSign_involutive P31) p (polynomialSign_baseResidueFixed (L 31)) q x)
  change entryTest (inMaximal PencilSource p (firstMove q)) sourceLabel sourceRows ↔ _
  rw [hs]
  exact entry_invariant _

theorem away_moved {q : FirstPlaces} (h : awayPacket q) : awayPacket (firstMove q) := by
  let := pencilBaseAlgebra familyOne familyOne_injective
  refine ⟨?_,fun hq => h.2 ((packet_moved q).mp hq)⟩
  exact move_poles (polynomialSign (L 31)) (fractionSign P31)
    (actual_base_commutes familyOne familyOne_injective (family₁_sign_fixed _))
    (fractionSign_involutive P31) (zeroPrime (L 31)) (polynomialSign_baseResidueFixed _)
    (physical src₁) (physical_sign src₁) q h.1

include hc in
theorem actual_first_partition :
    OrderedB.N%2 = (Module.finrank (K actualG0Family) (L 31) +
      (Nat.card (PacketSolutions ν) + Nat.card (Residual ν)))%2 :=
  raw_first hc actualFirst_original_mass

include hc in
theorem first_away (i : Fintype FirstPlaces) :
    OrderedB.N%2 = (Module.finrank (K actualG0Family) (L 31) +
      (Nat.card (NormalizedPacket ν) + firstWeight awayPacket i))%2 := by
  have h := actual_first_partition hc
  rw [normalized_triple,←residual_weight hc i]
  omega

#print axioms residual_weight
#print axioms packet_moved
#print axioms away_moved
#print axioms actual_first_partition
#print axioms first_away
end
end MultiplicationBudget.BReflection.GeometricMass
