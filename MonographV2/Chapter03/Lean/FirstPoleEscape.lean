import FirstPoleRegular
import FirstPoleSubset

/-! The parity of an entire set of escaping conjugates, with no pointwise
evenness assumption. The involution acts semilinearly on the base. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Semilinear Ideal
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 26000

variable {A : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    (K L E : Type) [Field K] [Field L] [Field E]
    [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [Algebra K E] [Algebra A E] [IsScalarTower A K E]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [FiniteDimensional K E] [IsGalois K E]
    [Algebra L E] [IsScalarTower K L E]
local notation "B" => integralClosure A L
local notation "C" => integralClosure A E

include K in
theorem sum_pole_parity {ι : Type} (α : A ≃+* A) (σ : L ≃+* L)
    (comm : CommutesBase α σ) (inv : Function.Involutive σ)
    (p : Ideal A) [p.IsMaximal] [Fintype (p.primesOver B)]
    (hp : BaseResidueFixed α p) (hn : p ≠ ⊥)
    (x : ι → L) (sign : ∀ i, σ (x i) = x i ∨ σ (x i) = -x i) :
    let g := restrictInvolution α σ comm inv
    let hg := restrict_commutes α σ comm inv
    let test := fun q : p.primesOver B =>
      (∃ h : primeAction α g hg p hp q = q, fixedResidueAuto α g hg p hp q h = 1) ∧
      ¬ ∀ i, regular q.val (x i)
    (∑ q ∈ Finset.univ.filter (fun q : p.primesOver B => ¬ ∀ i, regular q.val (x i)),
      q.val.ramificationIdx A * q.val.inertiaDeg A) % 2 =
      (∑ q ∈ Finset.univ.filter test, q.val.ramificationIdx A * q.val.inertiaDeg A) % 2 := by
  let g := restrictInvolution α σ comm inv
  let hg := restrict_commutes α σ comm inv
  let act := primeAction α g hg p hp
  have hi : Function.Involutive act :=
    primeAction_involutive α g hg p hp (restrict_involutive α σ comm inv)
  let poles := fun q : p.primesOver B => ¬ ∀ i, regular q.val (x i)
  let S := Finset.univ.filter poles
  have stable (q : p.primesOver B) (hq : q ∈ S) : act q ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun fin => ?_⟩
    apply (Finset.mem_filter.mp hq).2
    intro i
    have z : regular (act (act q)).val (x i) :=
      regular_reflection α p hp σ comm inv (act q) (x i) (sign i) (fin i)
    rw [hi q] at z
    exact z
  have : Module.IsTorsionFree A L := .trans_faithfulSMul A K L
  have : Module.Finite A B := IsIntegralClosure.finite A K L B
  have : Module.Free A B := IsIntegralClosure.module_free A K L B
  have : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain A K L B
  have hnB : p.map (algebraMap A B) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective A B)).mp.mt hn
  dsimp only
  refine (part_parity α g hg p hp (restrict_involutive α σ comm inv) hnB S stable).trans ?_
  have swap : S.filter (retained α g hg p hp) =
      Finset.univ.filter (fun q => retained α g hg p hp q ∧ poles q) := by
    ext q
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
    exact and_comm
  rw [swap]
  refine congrArg (fun n : ℕ => n%2) (Finset.sum_congr ?_ (fun _ _ => rfl))
  ext q
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

theorem escaping_parity {ι : Type} (α : A ≃+* A) (σ : L ≃+* L)
    (comm : CommutesBase α σ) (inv : Function.Involutive σ)
    (p : Ideal A) [p.IsMaximal] [Fintype (p.primesOver B)]
    (hp : BaseResidueFixed α p) (hn : p ≠ ⊥) (P : p.primesOver C)
    (x : ι → L) (sign : ∀ i, σ (x i) = x i ∨ σ (x i) = -x i) :
    let g := restrictInvolution α σ comm inv
    let hg := restrict_commutes α σ comm inv
    let test := fun q : p.primesOver B =>
      (∃ h : primeAction α g hg p hp q = q, fixedResidueAuto α g hg p hp q h = 1) ∧
      ¬ ∀ i, regular q.val (x i)
    Nat.card {s : L →ₐ[K] E // ¬∀ i, regular P.val (s (x i))} % 2 =
      (∑ q ∈ Finset.univ.filter test, q.val.ramificationIdx A * q.val.inertiaDeg A) % 2 := by
  rw [escape_count K L E p hn P x]
  exact sum_pole_parity K L α σ comm inv p hp hn x sign

#print axioms sum_pole_parity

#print axioms escaping_parity
end
end MultiplicationBudget.BReflection.GeometricMass
