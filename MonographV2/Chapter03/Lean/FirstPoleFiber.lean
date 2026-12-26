import FirstPoleBase
import AffineB.Main

/-! The finite set counted at the valuation and the centered original
fiber have the same points. The equivalence retains all 31 coordinates. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Semilinear Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000

variable (Ω : Type) [Field Ω] [Algebra PencilField Ω]

abbrev FirstEmb := @AlgHom PencilField PencilSource Ω _ _ _
  (pencilAlgebra familyOne familyOne_injective) _

def original (σ : FirstEmb Ω) : AffineB.Fiber (target Ω dst₁) := by
  let := pencilAlgebra familyOne familyOne_injective
  refine ⟨σ.toRingHom ∘ physical src₁,(AffineB.output_iff _ _).mpr ?_⟩
  funext j
  rw [←AffineB.map_F]
  change ((AffineB.F (physical src₁)).map σ.toRingHom).coeff j.val = _
  rw [coeff_map]
  change σ (OrderedB.values (AffineB.F (scale src₁ trueParam trueNormalized)) j) = _
  rw [true_unscaledOne]
  unfold target scale
  rw [map_mul,map_pow,on_parameter Ω familyOne familyOne_injective,
    on_constants Ω familyOne familyOne_injective]

theorem original_injective : Function.Injective (original Ω) := by
  intro σ τ h
  exact coordinates_injective Ω familyOne familyOne_injective src₁ (congrArg Subtype.val h)

variable [CharZero Ω] [IsAlgClosed Ω]
theorem original_bijective : Function.Bijective (original Ω) := by
  let := pencilAlgebra familyOne familyOne_injective
  have := actualPencilFinite familyOne familyOne_injective
  have : CharZero PencilField := inferInstance
  have : Algebra.IsSeparable PencilField PencilSource := inferInstance
  obtain ⟨fin,hcard,_⟩ := AffineB.generic_fibers (target_independent Ω dst₁)
  let := Fintype.ofFinite (AffineB.Fiber (target Ω dst₁))
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨original_injective Ω,?_⟩
  rw [←Nat.card_eq_fintype_card (α:=AffineB.Fiber (target Ω dst₁)),hcard]
  exact (AlgHom.card PencilField PencilSource Ω).trans actualFirstDegree

def originalEquiv : FirstEmb Ω ≃ AffineB.Fiber (target Ω dst₁) :=
  Equiv.ofBijective (original Ω) (original_bijective Ω)

theorem original_coordinates (σ : FirstEmb Ω) (j : Fin 31) :
    (originalEquiv Ω σ).val j = σ (physical src₁ j) := rfl

#print axioms original_injective
#print axioms original_bijective
#print axioms original_coordinates
end
end MultiplicationBudget.BReflection.GeometricMass
