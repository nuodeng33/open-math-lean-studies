module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Integral

@[expose] public section
namespace MultiplicationBudget.BReflection.Semilinear
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option linter.style.haveILetI false
variable {A K F:Type} [CommRing A] [IsDomain A] [Field K] [Field F]
  [Algebra A K] [Algebra A F] [Algebra K F] [IsScalarTower A K F]
  [IsFractionRing A K] [FiniteDimensional K F]
local notation "C" => integralClosure A F

def primeToField (q:Ideal C) [q.IsPrime] : Localization.AtPrime q→+*F :=
  IsLocalization.lift (M:=q.primeCompl) (g:=algebraMap C F) (fun x=>isUnit_iff_ne_zero.mpr (by
    intro h
    have h0:x.val=0:=Subtype.ext h
    exact x.property (h0 ▸ zero_mem _)))
omit [IsDomain A] in
lemma primeToField_map (q:Ideal C) [q.IsPrime] (x:C) :
    primeToField q (algebraMap C (Localization.AtPrime q) x)=x.val :=
  IsLocalization.lift_eq _ _
omit [IsDomain A] in
lemma primeToField_injective (q:Ideal C) [q.IsPrime] : Function.Injective (primeToField q) := by
  apply (IsLocalization.lift_injective_iff _).2
  intro x y
  constructor
  · intro H
    rw [IsLocalization.injective _ q.primeCompl_le_nonZeroDivisors H]
  · intro H
    rw [Subtype.ext H]
omit [IsDomain A] in
lemma primeToField_base (q:Ideal C) [q.IsPrime] (a:A) :
    primeToField q (algebraMap A (Localization.AtPrime q) a)=algebraMap A F a := by
  rw [IsScalarTower.algebraMap_apply A C (Localization.AtPrime q),primeToField_map]
  rfl

@[instance_reducible] def primeFieldAlg (q:Ideal C) [q.IsPrime] : Algebra (Localization.AtPrime q) F :=
  (primeToField q).toAlgebra

include K in
lemma primeFieldFraction (q:Ideal C) [q.IsPrime] :
    letI := primeFieldAlg q
    IsFractionRing (Localization.AtPrime q) F := by
  letI := primeFieldAlg q
  letI : FaithfulSMul (Localization.AtPrime q) F :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (primeToField_injective q)
  letI : IsFractionRing C F := integralClosure.isFractionRing_of_finite_extension K F
  apply IsFractionRing.of_field
  intro z
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (A:=C) z
  refine ⟨algebraMap C (Localization.AtPrime q) a,algebraMap C (Localization.AtPrime q) b,?_⟩
  change z=primeToField q (algebraMap C (Localization.AtPrime q) a)/primeToField q (algebraMap C (Localization.AtPrime q) b)
  rw [primeToField_map,primeToField_map]
  exact he.symm

#print axioms primeFieldFraction
end
end MultiplicationBudget.BReflection.Semilinear
