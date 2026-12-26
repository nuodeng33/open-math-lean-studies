import FirstPoleOverfield
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Basic

/-! The formula in an arbitrary algebraically closed valued extension
does not require any user-supplied splitting field or choice of a prime. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Ideal IntermediateField
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000

variable {A Γ : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    (K L Ω : Type) [Field K] [Field L] [Field Ω]
    [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsAlgClosed Ω]
    [LinearOrderedCommGroupWithZero Γ]
    (ν : Valuation Ω Γ)
    (bound : ∀ a : A, ν (algebraMap A Ω a) ≤ 1) (p : Ideal A) [p.IsPrime]
    (base : ∀ a : A, a ∈ p ↔ ν (algebraMap A Ω a) < 1)
local notation "B" => integralClosure A L

include bound base in
theorem valued_count {ι : Type} [Fintype (p.primesOver B)] (hn : p ≠ ⊥)
    (x : ι → L) :
    Nat.card {σ : L →ₐ[K] Ω // ¬∀ j, ν (σ (x j)) ≤ 1} =
      ∑ q ∈ Finset.univ.filter (fun q : p.primesOver B => ¬∀ j, regular q.val (x j)),
        q.val.ramificationIdx A * q.val.inertiaDeg A := by
  let E := normalClosure K L (AlgebraicClosure K)
  let φ : L →ₐ[K] E := (normalClosure.algHomEquiv K L (AlgebraicClosure K)).symm
    IsAlgClosed.lift
  let : Algebra L E := φ.toRingHom.toAlgebra
  have : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  let : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let i : E →ₐ[K] Ω := IsAlgClosed.lift
  exact geometric_escape K L E Ω ν bound p base hn i x

#print axioms valued_count
end
end MultiplicationBudget.BReflection.GeometricMass
