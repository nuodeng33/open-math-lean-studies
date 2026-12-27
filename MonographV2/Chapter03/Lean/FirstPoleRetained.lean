import FirstPoleResidual

/-! After removing the sixth packet, only fixed primes with trivial
residue action are needed. The removed packet is counted geometrically. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Semilinear Ideal MF25.BGenericSquare StagesB
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

section
variable {A : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    (K L : Type) [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
local notation "B" => integralClosure A L

include K in
theorem stable_family (α : A ≃+* A) (σ : L ≃+* L)
    (comm : CommutesBase α σ) (inv : Function.Involutive σ)
    (p : Ideal A) [p.IsMaximal] [Fintype (p.primesOver B)]
    (hp : BaseResidueFixed α p) (hn : p ≠ ⊥) (P : p.primesOver B → Prop)
    (closed : ∀ q, P q → P (onPlace α σ comm inv p hp q)) :
    let g := restrictInvolution α σ comm inv
    let hg := restrict_commutes α σ comm inv
    let keep := fun q : p.primesOver B =>
      (∃ h : primeAction α g hg p hp q = q, fixedResidueAuto α g hg p hp q h = 1) ∧ P q
    (∑ q ∈ Finset.univ.filter P, q.val.ramificationIdx A * q.val.inertiaDeg A) % 2 =
      (∑ q ∈ Finset.univ.filter keep, q.val.ramificationIdx A * q.val.inertiaDeg A) % 2 := by
  let g := restrictInvolution α σ comm inv
  let hg := restrict_commutes α σ comm inv
  let S := Finset.univ.filter P
  have stable (q : p.primesOver B) (hq : q ∈ S) : primeAction α g hg p hp q ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, closed q (Finset.mem_filter.mp hq).2⟩
  have : Module.IsTorsionFree A L := .trans_faithfulSMul A K L
  have : Module.Finite A B := IsIntegralClosure.finite A K L B
  have : Module.Free A B := IsIntegralClosure.module_free A K L B
  have : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain A K L B
  have hnB : p.map (algebraMap A B) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective A B)).mp.mt hn
  dsimp only
  refine (part_parity α g hg p hp (restrict_involutive α σ comm inv) hnB S stable).trans ?_
  refine congrArg (fun n : ℕ => n%2) (Finset.sum_congr ?_ (fun _ _ => rfl))
  ext q
  simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
  exact and_comm
end

def retainedAway (q : FirstPlaces) : Prop :=
  actualGood familyOne familyOne_special (family₁_sign_fixed _) q ∧ awayPacket q

theorem away_parity (i : Fintype FirstPlaces) :
    firstWeight awayPacket i % 2 = firstWeight retainedAway i % 2 := by
  let := pencilAlgebra familyOne familyOne_injective
  let := pencilBaseAlgebra familyOne familyOne_injective
  have := pencilTower familyOne familyOne_injective
  have := actualPencilFinite familyOne familyOne_injective
  have : CharZero PencilField := inferInstance
  have : Algebra.IsSeparable PencilField PencilSource := inferInstance
  let : Fintype ((zeroPrime (L 31)).primesOver (integralClosure PencilBase PencilSource)) := i
  have h := stable_family PencilField PencilSource (polynomialSign (L 31)) (fractionSign P31)
    (actual_base_commutes familyOne familyOne_injective (family₁_sign_fixed _))
    (fractionSign_involutive P31) (zeroPrime (L 31)) (polynomialSign_baseResidueFixed _)
    (zeroPrime_ne_bot (L 31)) awayPacket (fun _ h => away_moved h)
  unfold firstWeight
  dsimp only at h ⊢
  refine h.trans ?_
  refine congrArg (fun n : ℕ => n%2) (Finset.sum_congr ?_ (fun _ _ => rfl))
  ext q
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

theorem retained_parity {Ω Γ : Type} [Field Ω] [CharZero Ω] [Algebra PencilField Ω]
    [IsAlgClosed Ω] [LinearOrderedCommGroupWithZero Γ] {ν : Valuation Ω Γ}
    (hc : CenteredAtZero ν) (i : Fintype FirstPlaces) :
    OrderedB.N%2 = (Module.finrank (K actualG0Family) (L 31) +
      (Nat.card (NormalizedPacket ν) + firstWeight retainedAway i))%2 := by
  have := first_away hc i
  have := away_parity i
  omega

#print axioms stable_family
#print axioms away_parity
#print axioms retained_parity
end
end MultiplicationBudget.BReflection.GeometricMass
