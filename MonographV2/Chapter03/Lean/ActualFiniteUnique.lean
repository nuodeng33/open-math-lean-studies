import ActualCenterRamification
import FiniteNormalizedFactor
import CenterUniqueness

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000

abbrev PencilPrimes (f : Fin 31 → PolySource) (hs : Function.Injective (familySpecial f)) :=
  let := pencilBaseAlgebra f (polySub_injective f hs)
  (zeroPrime (L 31)).primesOver (integralClosure PencilBase PencilSource)

def normalizedFinite (f : Fin 31 → PolySource) (hs : Function.Injective (familySpecial f))
    (q : PencilPrimes f hs) : Prop :=
  let := pencilBaseAlgebra f (polySub_injective f hs)
  let := q.property.1
  ∀ j : Fin 31, ∃ a : Localization.AtPrime q.val, primeToField q.val a = trueNormalized j

private theorem finite_at_parameter (f : Fin 31 → PolySource)
    (hf : Function.Injective (familyPolySub f)) {T : Type} [CommRing T] [IsLocalRing T]
    (i : T →+* PencilSource) (hi : Function.Injective i)
    (b : PencilBase →+* T) (hb : i.comp b = baseEmbedding f hf)
    (x : Fin 31 → T) (hx : ∀ j, i (x j) = trueNormalized j)
    (ht : ¬ IsUnit (b X)) :
    ∃ k : FiniteCenterRing →+* T, IsLocalHom k ∧ i.comp k = finiteCenterToField := by
  let : Algebra ℚ T := (b.comp (algebraMap ℚ PencilBase)).toAlgebra
  let : Algebra ℚ (IsLocalRing.ResidueField T) :=
    ((IsLocalRing.residue T).comp (algebraMap ℚ T)).toAlgebra
  let Q : T →ₐ[ℚ] IsLocalRing.ResidueField T := { IsLocalRing.residue T with
    commutes' := fun _ => rfl }
  exact finite_normalized_factor f hf i hi b hb x hx Q IsLocalRing.residue_surjective
    ((IsLocalRing.residue_eq_zero_iff _).mpr ht)

theorem actualFinite_unique (f : Fin 31 → PolySource) (hs : Function.Injective (familySpecial f))
    (q : PencilPrimes f hs) (h : normalizedFinite f hs q) :
    q = actualCenterPrime f hs := by
  let hf := polySub_injective f hs
  let : Algebra PencilBase PencilSource := pencilBaseAlgebra f (polySub_injective f hs)
  have : q.val.IsPrime := q.property.1
  have : q.val.LiesOver (zeroPrime (L 31)) := q.property.2
  let T := Localization.AtPrime q.val
  let : CommRing T := OreLocalization.instCommRing (R:=integralClosure PencilBase PencilSource)
    (S:=q.val.primeCompl)
  let C₀ := integralClosure PencilBase PencilSource
  let i := primeToField q.val
  let b : PencilBase →+* T := algebraMap PencilBase T
  have hi : Function.Injective i := primeToField_injective _
  have hb : i.comp b = baseEmbedding f hf := by
    apply RingHom.ext
    intro a
    exact primeToField_base q.val a
  have ht : ¬ IsUnit (b X) := by
    have hx : algebraMap PencilBase C₀ X ∈ q.val := by
      change X ∈ q.val.comap (algebraMap PencilBase C₀)
      rw [← Ideal.under,← q.val.over_def (zeroPrime (L 31))]
      exact Ideal.subset_span (Set.mem_singleton _)
    change ¬IsUnit (algebraMap PencilBase T X)
    rw [IsScalarTower.algebraMap_apply PencilBase C₀ T]
    intro hu
    exact (IsLocalization.AtPrime.isUnit_to_map_iff T q.val _).mp hu hx
  change ∀ j : Fin 31, ∃ a : T, i a = trueNormalized j at h
  let x : Fin 31 → T := fun j => Classical.choose (h j)
  have hx : ∀ j, i (x j) = trueNormalized j := fun j => Classical.choose_spec (h j)
  obtain ⟨k,hk,hcomp⟩ := finite_at_parameter f hf i hi b hb x hx ht
  let : Algebra PencilBase FiniteCenterRing := actualCenterBaseAlg f hs
  let : Algebra FiniteCenterRing PencilSource := finiteCenterAlg
  let : @IsScalarTower PencilBase FiniteCenterRing PencilSource
      (actualCenterBaseAlg f hs).toSMul finiteCenterAlg.toSMul
      (pencilBaseAlgebra f hf).toSMul := actualCenterTower f hs
  let : IsFractionRing FiniteCenterRing PencilSource := finiteCenterFraction
  apply Subtype.ext
  exact center_of_local_factor q.val k hcomp

theorem actualCenter_normalized (f : Fin 31 → PolySource)
    (hs : Function.Injective (familySpecial f)) :
    normalizedFinite f hs (actualCenterPrime f hs) := by
  let hf := polySub_injective f hs
  let : Algebra PencilBase PencilSource := pencilBaseAlgebra f hf
  let : Algebra PencilField PencilSource := pencilAlgebra f hf
  let := pencilTower f hf
  let := actualPencilFinite f hf
  let : Algebra.IsSeparable PencilField PencilSource := inferInstance
  let : Module.IsTorsionFree PencilBase PencilSource :=
    .trans_faithfulSMul PencilBase PencilField PencilSource
  let : IsDedekindDomain (integralClosure PencilBase PencilSource) :=
    IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource _
  let : Algebra PencilBase FiniteCenterRing := actualCenterBaseAlg f hs
  let : Algebra FiniteCenterRing PencilSource := finiteCenterAlg
  let : @IsScalarTower PencilBase FiniteCenterRing PencilSource
      (actualCenterBaseAlg f hs).toSMul finiteCenterAlg.toSMul
      (pencilBaseAlgebra f hf).toSMul := actualCenterTower f hs
  let : IsFractionRing FiniteCenterRing PencilSource := finiteCenterFraction
  let q := actualCenterPrime f hs
  let : q.val.IsPrime := q.property.1
  let : q.val.LiesOver (zeroPrime (L 31)) := q.property.2
  have hi : Function.Injective (algebraMap PencilBase (integralClosure PencilBase PencilSource)) :=
    fun _ _ eq => baseEmbedding_injective f hf (congrArg Subtype.val eq)
  let : FaithfulSMul PencilBase (integralClosure PencilBase PencilSource) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  have hq : q.val ≠ ⊥ := ne_bot_of_le_ne_bot
    (Ideal.map_ne_bot_of_ne_bot (zeroPrime_ne_bot (L 31)))
    (Ideal.map_le_of_le_comap (q.val.over_def (zeroPrime (L 31))).le)
  intro j
  let p : PolySource := C (MvPolynomial.X j)
  obtain ⟨a,ha⟩ := center_realizes_finite (A:=PencilBase) (F:=PencilSource)
    PencilField hq (sourceToDVR p)
  exact ⟨a,ha.trans (finiteCenterToField_poly p)⟩

theorem normalizedFinite_iff (f : Fin 31 → PolySource) (hs : Function.Injective (familySpecial f))
    (q : PencilPrimes f hs) :
    normalizedFinite f hs q ↔ q = actualCenterPrime f hs :=
  ⟨actualFinite_unique f hs q, fun he => he.symm ▸ actualCenter_normalized f hs⟩

#print axioms actualFinite_unique
#print axioms actualCenter_normalized
#print axioms normalizedFinite_iff
end
end MultiplicationBudget.BReflection.Semilinear
