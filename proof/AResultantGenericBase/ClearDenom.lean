module

public import AResultantGenericBase.Witness
public import Mathlib.RingTheory.Localization.Away.Basic

/-! The localized good witness is a quotient by powers of one explicit denominator.
A nonzero witness at one sample produces a nonzero numerator in the original
coefficient ring, and every point in its principal open admits specialization. -/
@[expose] public section
namespace MultiplicationBudget.AResultant.Generic
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable (x : R) [IsLocalization.Away x S]
variable {K : Type*} [Field K]

/-- Including x means the principal open simultaneously excludes the inverted divisor. -/
def openNumerator (v : S) : R := x*(IsLocalization.Away.sec x v).1

theorem lifted_section (φ : R →+* K) (hu : IsUnit (φ x)) (v : S) :
    (IsLocalization.Away.lift (S:=S) x hu) v * φ x^(IsLocalization.Away.sec x v).2 =
      φ (IsLocalization.Away.sec x v).1 := by
  have h := congrArg (IsLocalization.Away.lift (S:=S) x hu) (IsLocalization.Away.sec_spec x v)
  simpa only [map_mul,IsLocalization.Away.lift_eq,map_pow] using h

theorem openNumerator_nonzero_at_sample (φ : R →+* K) (hx : φ x ≠ 0) (v : S)
    (hv : (IsLocalization.Away.lift (S:=S) x (isUnit_iff_ne_zero.mpr hx)) v ≠ 0) :
    φ (openNumerator x v) ≠ 0 := by
  have h := lifted_section x φ (isUnit_iff_ne_zero.mpr hx) v
  unfold openNumerator
  rw [map_mul,←h]
  exact mul_ne_zero hx (mul_ne_zero hv (pow_ne_zero _ hx))

theorem openNumerator_ne_zero (φ : R →+* K) (hx : φ x ≠ 0) (v : S)
    (hv : (IsLocalization.Away.lift (S:=S) x (isUnit_iff_ne_zero.mpr hx)) v ≠ 0) :
    openNumerator x v ≠ 0 := by
  intro hz
  exact openNumerator_nonzero_at_sample x φ hx v hv (by rw [hz,map_zero])

theorem specialization_of_openNumerator (φ : R →+* K) (v : S)
    (h : φ (openNumerator x v) ≠ 0) :
    ∃ ψ : S →+* K, ψ.comp (algebraMap R S) = φ ∧ ψ v ≠ 0 := by
  unfold openNumerator at h
  rw [map_mul,mul_ne_zero_iff] at h
  let ψ := IsLocalization.Away.lift (S:=S) x (isUnit_iff_ne_zero.mpr h.1)
  refine ⟨ψ,IsLocalization.Away.lift_comp _ _,?_⟩
  intro hz
  have he := lifted_section x φ (isUnit_iff_ne_zero.mpr h.1) v
  change ψ v * _ = _ at he
  exact h.2 (by rw [←he,hz,zero_mul])

end
end MultiplicationBudget.AResultant.Generic
