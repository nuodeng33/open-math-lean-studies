import ClosureLocalEquiv
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RamificationInertia.Inertia
namespace MultiplicationBudget.BReflection.Semilinear
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option linter.style.haveILetI false
variable {A R K F:Type} [CommRing A] [CommRing R] [IsDomain A] [IsDomain R]
  [Field K] [Field F] [Algebra A K] [Algebra K F] [Algebra A F] [IsScalarTower A K F]
  [Algebra A R] [Algebra R F] [IsScalarTower A R F]
  [IsFractionRing A K] [IsFractionRing R F] [IsIntegrallyClosed R] [IsLocalRing R]
  [IsDedekindDomain (integralClosure A F)] [FiniteDimensional K F]
local notation "C" => integralClosure A F
local notation "q" => centerPrime A R F
local notation "T" => Localization.AtPrime (centerPrime A R F)

include K in
omit [IsDomain R] in
theorem centerRamification_one (p:Ideal A) [p.IsMaximal] [(centerPrime A R F).LiesOver p]
    (hq:q≠⊥) (hpR:p.map (algebraMap A R)=IsLocalRing.maximalIdeal R) :
    (centerPrime A R F).ramificationIdx A=1 := by
  letI : IsDiscreteValuationRing T :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hq T
  apply Ideal.IsDedekindDomain.ramificationIdx_eq_of_map_eq_pow p q 1
  rw [pow_one]
  let e := centerLocalEquiv (K:=K) hq
  have he : ∀ I:Ideal T,(I.map e.toRingHom).comap e.toRingHom=I :=
    fun I=>Ideal.comap_map_of_bijective _ e.bijective
  rw [←he (p.map (algebraMap A T)),←he (IsLocalRing.maximalIdeal T),Ideal.map_map]
  have H : e.toRingHom.comp (algebraMap A T)=algebraMap A R := RingHom.ext (centerLocalEquiv_base (K:=K) hq)
  have Hm : (IsLocalRing.maximalIdeal T).map e.toRingHom=IsLocalRing.maximalIdeal R := IsLocalRing.map_ringEquiv_maximalIdeal e
  rw [H,hpR,Hm]

def centerResidueIso [(centerPrime A R F).IsMaximal] (hq:q≠⊥) : (C⧸q) ≃+* IsLocalRing.ResidueField R :=
  (IsLocalization.AtPrime.equivQuotMaximalIdeal q T).toRingEquiv.trans
    (Ideal.quotientEquiv _ _ (centerLocalEquiv (K:=K) hq)
      (IsLocalRing.map_ringEquiv_maximalIdeal (centerLocalEquiv (K:=K) hq)).symm)

omit [IsDomain R] in
lemma centerResidueIso_mk [(centerPrime A R F).IsMaximal] (hq:q≠⊥) (x:C) :
    centerResidueIso (K:=K) hq (Ideal.Quotient.mk q x)=IsLocalRing.residue R (closureToLocal (R:=R) x) := by
  change Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)
    (centerLocalEquiv (K:=K) hq (algebraMap C T x))=_
  exact congrArg (Ideal.Quotient.mk _) (centerToLocal_map x)

#print axioms centerRamification_one
#print axioms centerResidueIso_mk
end
end MultiplicationBudget.BReflection.Semilinear
