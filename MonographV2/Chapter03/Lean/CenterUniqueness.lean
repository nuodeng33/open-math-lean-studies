import ClosureLocalEquiv
import PrimeLocalField

namespace MultiplicationBudget.BReflection.Semilinear
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {A R F : Type} [CommRing A] [IsDomain A] [CommRing R] [IsDomain R] [Field F]
    [Algebra A F] [Algebra A R] [Algebra R F] [IsScalarTower A R F]
    [IsFractionRing R F] [IsIntegrallyClosed R] [IsLocalRing R]
local notation "C" => integralClosure A F

/- A local factorization in the same function field determines the prime.
We use both implications in the local unit test. -/
omit [IsDomain A] [IsDomain R] in
theorem center_of_local_factor (q : Ideal C) [q.IsPrime]
    (k : R →+* Localization.AtPrime q) [IsLocalHom k]
    (hk : (primeToField q).comp k = algebraMap R F) : q = centerPrime A R F := by
  ext a
  have he : k (closureToLocal (R:=R) a) = algebraMap C (Localization.AtPrime q) a := by
    apply primeToField_injective q
    rw [primeToField_map]
    exact (DFunLike.congr_fun hk _).trans (closureToLocal_spec a)
  change a ∈ q ↔ ¬IsUnit (closureToLocal (R:=R) a)
  constructor
  · intro ha hu
    have h := hu.map k
    rw [he] at h
    exact ((IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime q) q a).mp h) ha
  · intro h
    by_contra hn
    apply h
    apply isUnit_of_map_unit k
    rw [he]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff _ q _).mpr hn

variable (K : Type) [Field K] [Algebra A K] [Algebra K F] [IsScalarTower A K F]
  [IsFractionRing A K] [IsDedekindDomain (integralClosure A F)] [FiniteDimensional K F]

include K in
omit [IsDomain R] in
theorem center_realizes_finite (h : centerPrime A R F ≠ ⊥) (x : R) :
    ∃ a : Localization.AtPrime (centerPrime A R F),
      primeToField (centerPrime A R F) a = algebraMap R F x := by
  let q := centerPrime A R F
  let e := centerLocalEquiv (K:=K) h
  have hcomp : (algebraMap R F).comp e.toRingHom = primeToField q := by
    apply IsLocalization.ringHom_ext q.primeCompl
    apply RingHom.ext
    intro y
    change algebraMap R F (centerToLocal (R:=R)
      (algebraMap C (Localization.AtPrime q) y)) =
      primeToField q (algebraMap C (Localization.AtPrime q) y)
    rw [centerToLocal_map,closureToLocal_spec,primeToField_map]
  refine ⟨e.symm x,?_⟩
  exact (DFunLike.congr_fun hcomp (e.symm x)).symm.trans
    (congrArg (algebraMap R F) (e.apply_symm_apply x))

#print axioms center_of_local_factor
#print axioms center_realizes_finite
end
end MultiplicationBudget.BReflection.Semilinear
