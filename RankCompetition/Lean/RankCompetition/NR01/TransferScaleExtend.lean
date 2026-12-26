module

public import RankCompetition.NR01.TransferScaleLength
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! An automorphism of a coefficient subring of the complex
numbers extends to the ambient field. Fix a transcendence
basis, act on coefficients, and extend over its algebraic
closure. No continuity is asserted. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale

theorem extend_coeff {R : Type*} [CommRing R] [Algebra R ℂ] [FaithfulSMul R ℂ]
    (e : R ≃+* R) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x : R, σ (algebraMap R ℂ x) = algebraMap R ℂ (e x) := by
  obtain ⟨ι,t,h⟩ := exists_isTranscendenceBasis' R ℂ
  let A := Algebra.adjoin R (Set.range t)
  let _ : IsAlgClosure A ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis t h
  let f : MvPolynomial ι R ≃ₐ[R] A := h.1.aevalEquiv
  let g : A ≃+* A :=
    f.symm.toRingEquiv.trans ((MvPolynomial.mapEquiv ι e).trans f.toRingEquiv)
  have hg (x : R) : g (algebraMap R A x) = algebraMap R A (e x) := by
    change f ((MvPolynomial.mapEquiv ι e) (f.symm (algebraMap R A x))) = _
    rw [f.symm.commutes,MvPolynomial.mapEquiv_apply]
    change f (MvPolynomial.map _ (MvPolynomial.C x)) = _
    rw [MvPolynomial.map_C]
    exact f.commutes (e x)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ g,fun x => ?_⟩
  change IsAlgClosure.equivOfEquiv ℂ ℂ g (algebraMap A ℂ (algebraMap R A x)) =
    algebraMap A ℂ (algebraMap R A (e x))
  rw [IsAlgClosure.equivOfEquiv_algebraMap,hg]

end RankCompetition.NR01.Transfer.Scale
