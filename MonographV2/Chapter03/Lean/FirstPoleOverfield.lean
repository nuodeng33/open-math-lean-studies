import FirstPoleValuation
import FirstPoleRegular
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Count escape in an algebraically closed valued field. Its value group
is arbitrary. Only integrality and the center on the base are needed. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Ideal
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000

variable (K L E Ω : Type) [Field K] [Field L] [Field E] [Field Ω]
    [Algebra K L] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [Normal K E]
    [Algebra K Ω] [IsAlgClosed Ω]

theorem extend_embeddings (i : E →ₐ[K] Ω) :
    Function.Bijective (fun σ : L →ₐ[K] E => i.comp σ) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · intro f g h
    exact AlgHom.ext fun x => i.injective (DFunLike.congr_fun h x)
  rw [AlgHom.card K L Ω]
  apply AlgHom.card_of_splits
  intro x
  rw [← minpoly.algebraMap_eq (algebraMap L E).injective x]
  exact Normal.splits (inferInstance : Normal K E) _

def embeddingEquiv (i : E →ₐ[K] Ω) : (L →ₐ[K] E) ≃ (L →ₐ[K] Ω) :=
  Equiv.ofBijective _ (extend_embeddings K L E Ω i)

variable {A Γ : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    [Algebra A K] [IsFractionRing A K]
    [Algebra A L] [IsScalarTower A K L]
    [Algebra A E] [IsScalarTower A K E]
    [Algebra A Ω] [IsScalarTower A K Ω]
    [FiniteDimensional K E] [Algebra.IsSeparable K E]
    [LinearOrderedCommGroupWithZero Γ]
    (ν : Valuation Ω Γ)
    (bound : ∀ a : A, ν (algebraMap A Ω a) ≤ 1) (p : Ideal A) [p.IsPrime]
    (base : ∀ a : A, a ∈ p ↔ ν (algebraMap A Ω a) < 1)
local notation "B" => integralClosure A L
local notation "C" => integralClosure A E

omit [p.IsPrime] [Normal K E] [IsAlgClosed Ω] in
include bound base in
theorem place_over (hn : p ≠ ⊥) (i : E →ₐ[K] Ω) :
    ∃ P : p.primesOver C, ∀ x : E, (ν (i x) ≤ 1 ↔ regular P.val x) := by
  have hi (a : A) : i (algebraMap A E a) = algebraMap A Ω a := by
    rw [IsScalarTower.algebraMap_apply A K E,i.commutes,←IsScalarTower.algebraMap_apply A K Ω]
  have h₁ (a : A) : ν (i.toRingHom (algebraMap A E a)) ≤ 1 := by
    change ν (i _) ≤ 1
    rw [hi]
    exact bound a
  have h₂ (a : A) : a ∈ p ↔ ν (i.toRingHom (algebraMap A E a)) < 1 := by
    change a ∈ p ↔ ν (i _) < 1
    rw [hi]
    exact base a
  exact ⟨inducedPrime ν i.toRingHom h₁ p h₂, fun x =>
    bounded_iff_regular ν i.toRingHom h₁ p h₂ K hn x⟩

include bound base E in
theorem geometric_escape {ι : Type} [Fintype (p.primesOver B)] (hn : p ≠ ⊥)
    (i : E →ₐ[K] Ω) (x : ι → L) :
    Nat.card {σ : L →ₐ[K] Ω // ¬∀ j, ν (σ (x j)) ≤ 1} =
      ∑ q ∈ Finset.univ.filter (fun q : p.primesOver B => ¬∀ j, regular q.val (x j)),
        q.val.ramificationIdx A * q.val.inertiaDeg A := by
  have : IsGalois K E := {}
  obtain ⟨P,hP⟩ := place_over K E Ω ν bound p base hn i
  refine Eq.trans ?_ (escape_count K L E p hn P x)
  apply Nat.card_congr
  exact (Equiv.subtypeEquiv (embeddingEquiv K L E Ω i) (fun σ =>
    not_congr (forall_congr' fun j => (hP (σ (x j))).symm))).symm

#print axioms extend_embeddings
#print axioms place_over
#print axioms geometric_escape
end
end MultiplicationBudget.BReflection.GeometricMass
