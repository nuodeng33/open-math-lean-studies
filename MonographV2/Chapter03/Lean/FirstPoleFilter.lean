import FirstPoleNormal

/-! Count an arbitrary set of embeddings when its defining property
can be read from the contracted place. This permits strict inequalities,
intersections, and removal of a packet before computing the degree. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Ideal IntermediateField
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 19000

section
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
theorem selected_count [Fintype (p.primesOver B)] (hn : p ≠ ⊥)
    (U : (L →ₐ[K] Ω) → Prop) (W : p.primesOver B → Prop) [DecidablePred W]
    (descend : ∀ (σ : L →ₐ[K] Ω) (q : p.primesOver B),
      (∀ x : L, ν (σ x) ≤ 1 ↔ regular q.val x) → (U σ ↔ W q)) :
    Nat.card {σ : L →ₐ[K] Ω // U σ} =
      ∑ q ∈ Finset.univ.filter W, q.val.ramificationIdx A * q.val.inertiaDeg A := by
  let E := normalClosure K L (AlgebraicClosure K)
  let φ : L →ₐ[K] E := (normalClosure.algHomEquiv K L (AlgebraicClosure K)).symm
    IsAlgClosed.lift
  let : Algebra L E := φ.toRingHom.toAlgebra
  have : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  let : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let i : E →ₐ[K] Ω := IsAlgClosed.lift
  obtain ⟨P,hP⟩ := place_over K E Ω ν bound p base hn i
  refine Eq.trans ?_ (count_places K L E p P W)
  apply Nat.card_congr
  refine (Equiv.subtypeEquiv (embeddingEquiv K L E Ω i) (fun σ => ?_)).symm
  apply Iff.symm
  apply descend
  intro x
  exact (hP (σ x)).trans (regular_at_contraction K L E p hn P σ x)

end

variable {A Γ : Type} [CommRing A]
    (K L Ω : Type) [Field K] [Field L] [Field Ω]
    [Algebra A L] [Algebra K L] [Algebra K Ω]
    [LinearOrderedCommGroupWithZero Γ] (ν : Valuation Ω Γ) (p : Ideal A)
local notation "B" => integralClosure A L

def inMaximal (q : p.primesOver B) (x : L) : Prop := x = 0 ∨ ¬regular q.val (x⁻¹)

theorem small_iff (σ : L →ₐ[K] Ω) (q : p.primesOver B)
    (test : ∀ x : L, ν (σ x) ≤ 1 ↔ regular q.val x) (x : L) :
    ν (σ x) < 1 ↔ inMaximal L p q x := by
  by_cases he : x = 0
  · simp [inMaximal,he]
  have hn : ν (σ x) ≠ 0 := by
    exact ν.ne_zero_iff.mpr ((map_ne_zero_iff _ σ.injective).mpr he)
  rw [inMaximal,or_iff_right he,←test,map_inv₀,map_inv₀,not_le]
  exact (one_lt_inv₀ (pos_of_ne_zero hn)).symm

#print axioms selected_count
#print axioms small_iff
end
end MultiplicationBudget.BReflection.GeometricMass
