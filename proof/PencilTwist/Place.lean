module

public import PencilTwist.Weights

@[expose] public section

namespace MultiplicationBudget.PencilTwist
open Polynomial BReflection.Semilinear
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000

variable {F E : Type} [Field F] [Field E]

/-- The coefficient embedding, local parameter and full residue degree
are all taken at a prime of the original integral closure. -/
theorem odd_place (z : E) (hz : z ≠ 0)
    [Algebra F[X] E] [Algebra (FractionRing F[X]) E]
    [IsScalarTower F[X] (FractionRing F[X]) E]
    [FiniteDimensional (FractionRing F[X]) E] [Algebra.IsSeparable (FractionRing F[X]) E]
    (hX : algebraMap F[X] E X = z⁻¹)
    (ho : Odd (Module.finrank (FractionRing F[X]) E))
    (contra : ∀ (T : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T]
        [Algebra T E] [IsFractionRing T E] (b : F →+* T),
      (∀ a, algebraMap T E (b a) = algebraMap F[X] E (C a)) →
      OddPole T z →
      (letI := ((IsLocalRing.residue T).comp b).toAlgebra
       Odd (Module.finrank F (IsLocalRing.ResidueField T))) → False) : False := by
  let K := FractionRing F[X]
  let D := integralClosure F[X] E
  let : Module.IsTorsionFree F[X] E := .trans_faithfulSMul F[X] K E
  let : IsDedekindDomain D := IsIntegralClosure.isDedekindDomain F[X] K E D
  obtain ⟨q,he,hf⟩ := odd_prime (origin F) ho
  let : q.val.IsPrime := q.property.1
  let : q.val.LiesOver (origin F) := q.property.2
  let : q.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal q.val (origin F)
  have hq : q.val ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver origin_ne q.property
  let T := Localization.AtPrime q.val
  let : IsDiscreteValuationRing T :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain D hq T
  let : Algebra T E := primeFieldAlg q.val
  let : IsFractionRing T E := primeFieldFraction (K:=K) q.val
  let b : F →+* T := ground q.val
  have hb : ∀ a, algebraMap T E (b a) = algebraMap F[X] E (C a) :=
    fun a => primeToField_base q.val (C a)
  let t := algebraMap F[X] T X
  have ht : algebraMap T E t = z⁻¹ := (primeToField_base q.val X).trans hX
  have ht0 : t ≠ 0 := fun e => inv_ne_zero hz (ht.symm.trans (by rw [e,map_zero]))
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible T
  obtain ⟨n,u,h⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht0 hπ
  have hn : q.val.ramificationIdx F[X] = n := by
    apply Ideal.IsDedekindDomain.ramificationIdx_eq_of_map_eq_pow (origin F) q.val
    change Ideal.map (algebraMap F[X] T) (origin F) = IsLocalRing.maximalIdeal T ^ n
    conv => lhs; arg 2; rw [origin_span]
    rw [Ideal.map_span,Set.image_singleton]
    change Ideal.span {t} = _
    rw [h,Ideal.span_singleton_mul_left_unit u.isUnit,←Ideal.span_singleton_pow,
        ←(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ]
  have he' : Odd n := hn ▸ he
  have hscale : z * (algebraMap T E π)^n = algebraMap T E (↑u⁻¹ : T) := by
    rw [h,map_mul,map_pow] at ht
    apply mul_left_cancel₀ (u.isUnit.map (algebraMap T E)).ne_zero
    rw [←map_mul,Units.mul_inv,map_one,mul_left_comm,ht,mul_inv_cancel₀ hz]
  refine contra T b hb ⟨π,hπ,n,he',u⁻¹,hscale⟩ ?_
  exact (residue_degree (F:=F) q.val) ▸ hf

#print axioms odd_place
end
end MultiplicationBudget.PencilTwist
