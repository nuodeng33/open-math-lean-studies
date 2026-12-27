import ClosureToLocal
import SameFractionLocal
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.Dvr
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
omit [IsDomain A] [IsDomain R] [IsDedekindDomain (integralClosure A F)] in
lemma centerToLocal_injective : Function.Injective (centerToLocal (A:=A) (R:=R) (F:=F)) := by
  apply (IsLocalization.lift_injective_iff _).2
  intro x y
  constructor
  · intro h
    rw [IsLocalization.injective T (centerPrime A R F).primeCompl_le_nonZeroDivisors h]
  · intro h
    rw [closureToLocal_injective h]

@[instance_reducible] def centerFractionAlg : Algebra T F :=
  ((algebraMap R F).comp (centerToLocal (A:=A) (R:=R) (F:=F))).toAlgebra

include K in
omit [IsDomain R] [IsDedekindDomain (integralClosure A F)] in
lemma centerFraction :
    letI := centerFractionAlg (A:=A) (R:=R) (F:=F)
    IsFractionRing T F := by
  letI := centerFractionAlg (A:=A) (R:=R) (F:=F)
  have hI : Function.Injective (algebraMap T F) :=
    (IsFractionRing.injective R F).comp centerToLocal_injective
  letI : FaithfulSMul T F := (faithfulSMul_iff_algebraMap_injective _ _).2 hI
  letI : IsFractionRing C F := integralClosure.isFractionRing_of_finite_extension K F
  apply IsFractionRing.of_field
  intro z
  obtain ⟨a,b,hb,he⟩:=IsFractionRing.div_surjective (A:=C) z
  refine ⟨algebraMap C T a,algebraMap C T b,?_⟩
  change z=algebraMap R F (centerToLocal (algebraMap C T a))/
    algebraMap R F (centerToLocal (algebraMap C T b))
  rw [centerToLocal_map,centerToLocal_map,closureToLocal_spec,closureToLocal_spec]
  exact he.symm

/- The genuine normalization localization at the canonical center is the
original valuation ring; this substitutes the usual local-Hensel isomorphism. -/
include K in
def centerLocalEquiv (hq:q≠⊥) : T≃+*R := by
  letI := centerFractionAlg (A:=A) (R:=R) (F:=F)
  letI := centerFraction (A:=A) (R:=R) (K:=K) (F:=F)
  letI : IsDiscreteValuationRing T :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hq T
  refine RingEquiv.ofBijective centerToLocal ⟨centerToLocal_injective,?_⟩
  exact local_dvr_same_fraction (R:=T) (S:=R) (F:=F) centerToLocal (IsFractionRing.injective R F) fun _=>rfl

include K in
omit [IsDomain R] in
lemma centerLocalEquiv_base (hq:q≠⊥) (a:A) :
    (centerLocalEquiv (K:=K) hq) (algebraMap A T a)=algebraMap A R a := by
  change centerToLocal (algebraMap A T a)=_
  rw [IsScalarTower.algebraMap_apply A C T,centerToLocal_map,closureToLocal_base]

#print axioms centerLocalEquiv
#print axioms centerLocalEquiv_base
end
end MultiplicationBudget.BReflection.Semilinear
