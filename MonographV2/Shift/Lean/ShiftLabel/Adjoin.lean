module
public import ShiftLabel.Generic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

/-! Transport along the canonical isomorphism to the generated field. -/
@[expose] public section
namespace MultiplicationBudget.Ch3Shift
open Polynomial
noncomputable section
set_option maxHeartbeats 2000000

theorem adjoin_root_six {ι E : Type*} [Field E] [Algebra ℚ E]
    (y : ι → E) (hy : AlgebraicIndependent ℚ y)
    (p : (MvPolynomial ι ℚ)[X]) (φ : MvPolynomial ι ℚ →+* ℚ)
    (cap : p.natDegree ≤ 6) (spec : p.map φ = published (X : ℚ[X]))
    (t : E) (ht : (p.map (MvPolynomial.aeval y).toRingHom).eval t = 0) :
    6 ∣ Module.finrank ↥(IntermediateField.adjoin ℚ (Set.range y)) E := by
  let R := MvPolynomial ι ℚ
  let K := FractionRing R
  let F := ↥(IntermediateField.adjoin ℚ (Set.range y))
  let : SMul ℚ F := (IntermediateField.adjoin ℚ (Set.range y)).algebra'.toSMul
  let e : K ≃+* F := hy.aevalEquivField.toRingEquiv
  obtain ⟨hd, hir⟩ := sextic_specializes K p φ cap spec
  apply root_degree_six F ((p.map (algebraMap R K)).map e) (t:=t)
  · rw [natDegree_map_eq_of_injective e.injective,hd]
  · rw [← mapEquiv_apply,MulEquiv.irreducible_iff]
    exact hir
  · have equiv : ((algebraMap F E).comp e.toRingHom).comp (algebraMap R K) =
        (MvPolynomial.aeval y).toRingHom := by
      apply RingHom.ext
      intro a
      exact hy.aevalEquivField_algebraMap_apply_coe a
    rw [← eval_map_algebraMap, map_map, map_map]
    change (p.map (((algebraMap F E).comp e.toRingHom).comp (algebraMap R K))).eval t = 0
    rw [equiv]
    exact ht

#print axioms adjoin_root_six
end
end MultiplicationBudget.Ch3Shift
