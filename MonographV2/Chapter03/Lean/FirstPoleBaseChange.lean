import FirstPoleParameter

/-! Count at the physical scale. Evenness is required only of the
total escaping set. An individual point can have odd weight. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Ideal Semilinear
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000

variable {A Γ : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    (K L Ω : Type) [Field K] [Field L] [Field Ω]
    [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra K Ω] [IsAlgClosed Ω]
    [LinearOrderedCommGroupWithZero Γ]
    (ν : Valuation Ω Γ)
    (bound : ∀ a : A, ν (algebraMap K Ω (algebraMap A K a)) ≤ 1)
local notation "B" => integralClosure A L

include bound in
theorem over_base {ι : Type} (α : A ≃+* A) (σ : L ≃+* L)
    (comm : CommutesBase α σ) (inv : Function.Involutive σ)
    (p : Ideal A) [p.IsMaximal] [Fintype (p.primesOver B)]
    (hp : BaseResidueFixed α p) (hn : p ≠ ⊥) (base : ∀ a : A, a ∈ p ↔ ν (algebraMap K Ω (algebraMap A K a)) < 1)
    (x : ι → L) (sign : ∀ i, σ (x i) = x i ∨ σ (x i) = -x i) :
    let g := restrictInvolution α σ comm inv
    let hg := restrict_commutes α σ comm inv
    let test := fun q : p.primesOver B =>
      (∃ h : primeAction α g hg p hp q = q, fixedResidueAuto α g hg p hp q h = 1) ∧
      ¬ ∀ i, regular q.val (x i)
    Nat.card {s : L →ₐ[K] Ω // ¬∀ i, ν (s (x i)) ≤ 1} % 2 =
      (∑ q ∈ Finset.univ.filter test, q.val.ramificationIdx A * q.val.inertiaDeg A) % 2 := by
  let : Algebra A Ω := ((algebraMap K Ω).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact valued_parity K L Ω ν bound α σ comm inv p hp hn base x sign

#print axioms over_base
end
end MultiplicationBudget.BReflection.GeometricMass
