import FirstPoleClosure
import FirstPoleTransport

/-! Escape can be tested in the single chosen overfield, with the actual
source entries evaluated under each embedding. The counting weights
come from the primes of the middle normalization. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Ideal
open scoped Classical
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 28000

variable {A : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    (K L E : Type) [Field K] [Field L] [Field E]
    [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [Algebra K E] [Algebra A E] [IsScalarTower A K E]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [FiniteDimensional K E] [IsGalois K E]
    [Algebra L E] [IsScalarTower K L E]
    (p : Ideal A) [p.IsPrime]
local notation "B" => integralClosure A L
local notation "C" => integralClosure A E

omit [p.IsPrime] [FiniteDimensional K E] [IsGalois K E] [Algebra L E] [IsScalarTower K L E] in
theorem regular_at_contraction (hn : p ≠ ⊥) (P : p.primesOver C) (σ : L →ₐ[K] E) (x : L) :
    regular P.val (σ x) ↔ regular (pull p (galRestrict' A B C σ) P).val x := by
  let f := galRestrict' A B C σ
  let q := pull p f P
  have : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain A K L B
  have : Module.IsTorsionFree A L := .trans_faithfulSMul A K L
  have : Module.Free A B := IsIntegralClosure.module_free A K L B
  have ne : q.val ≠ ⊥ := ne_bot_of_mem_primesOver hn q.property
  have : IsDiscreteValuationRing (Localization.AtPrime q.val) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
      B ne (Localization.AtPrime q.val)
  exact regular_map_iff K q.val P.val f.toRingHom σ.toRingHom
    (fun b => algebraMap_galRestrict'_apply A B C σ b) rfl x

theorem escape_count {ι : Type} [Fintype (p.primesOver B)] (hn : p ≠ ⊥)
    (P : p.primesOver C) (x : ι → L) :
    Nat.card {σ : L →ₐ[K] E // ¬∀ i, regular P.val (σ (x i))} =
      ∑ q ∈ Finset.univ.filter (fun q : p.primesOver B => ¬∀ i, regular q.val (x i)),
        q.val.ramificationIdx A * q.val.inertiaDeg A := by
  let W := fun q : p.primesOver B => ¬∀ i, regular q.val (x i)
  refine Eq.trans ?_ (count_places K L E p P W)
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro σ
  exact not_congr (forall_congr' fun i => regular_at_contraction K L E p hn P σ (x i))

#print axioms regular_at_contraction
#print axioms escape_count
end
end MultiplicationBudget.BReflection.GeometricMass
