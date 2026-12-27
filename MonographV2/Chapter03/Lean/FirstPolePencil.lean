import FirstPoleCoordinates
import RawMassShared

/-! Apply the equivalence with physical escaping points to each certified
raw mass identity. The two residual degrees are those in the original
pencils. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Semilinear Polynomial MF25.BGenericSquare MultiplicationBudget.StagesB
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 29000

variable {Ω Γ : Type} [Field Ω] [Algebra PencilField Ω] [IsAlgClosed Ω]
    [LinearOrderedCommGroupWithZero Γ] {ν : Valuation Ω Γ} (hc : CenteredAtZero ν)
    (c : Level) (f : Fin 31 → PolySource) (hs : Function.Injective (familySpecial f))
    (fixed : ∀ j, polynomialSign P31 (f j) = f j)

theorem raw_to_sum {n d : ℕ} (H : actualRawMass c f hs fixed n d) :
    ∃ i : Fintype (BasePlaces f (polySub_injective f hs)),
      n%2 = (d + retainedWeight c f (polySub_injective f hs) fixed i)%2 := by
  obtain ⟨i,h⟩ := H
  refine ⟨i,h.trans ?_⟩
  let := pencilBaseAlgebra f (polySub_injective f hs)
  let := i
  unfold retainedWeight
  dsimp only
  refine congrArg (fun z : ℕ => (d+z)%2) (Finset.sum_congr ?_ (fun _ _ => rfl))
  ext q
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

include hc in
theorem raw_to_conjugates {n d : ℕ} (H : actualRawMass c f hs fixed n d) :
    n%2 = (d + numberOfPoles ν c f (polySub_injective f hs))%2 := by
  obtain ⟨i,h⟩ := raw_to_sum c f hs fixed H
  have hp := coordinate_parity c f (polySub_injective f hs) fixed hc i
  omega

include hc in
theorem raw_first [CharZero Ω] {n d : ℕ}
    (H : actualRawMass src₁ familyOne familyOne_special (family₁_sign_fixed _) n d) :
    n%2 = (d + (Nat.card (PacketSolutions ν) + Nat.card (Residual ν)))%2 := by
  obtain ⟨i,h⟩ := raw_to_sum _ _ _ _ H
  have hp := first_pencil_partition hc i
  change n%2 = (d + retainedWeight src₁ familyOne familyOne_injective (family₁_sign_fixed _) i)%2 at h
  omega

#print axioms raw_to_sum
#print axioms raw_to_conjugates
#print axioms raw_first
end
end MultiplicationBudget.BReflection.GeometricMass
