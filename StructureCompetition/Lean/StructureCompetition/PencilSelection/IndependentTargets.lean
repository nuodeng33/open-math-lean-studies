module

public import StructureCompetition.PencilSelection.SevenImage
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Data.Finsupp.Encodable

/-!
# Almost every real degree-forty-four coefficient vector is independent

SEVEN-FLAG.md §1 in the real coefficient space. The exceptional
rational relations are countable, and each has a null zero set.
Semialgebraicity of the actual full image lets us test independent
real outputs when transferring a vanishing worst error.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open MeasureTheory RealProjection

abbrev RationalRelation := MvPolynomial (Fin 45) ℚ

def targetData (x : Target44) : Fin 45 → ℝ := fun i => (targetPoly x).coeff i.val

theorem countable_relations : Countable RationalRelation := by
  apply Function.Surjective.countable
    (f := AddMonoidAlgebra.ofCoeff (R := ℚ) (M := Fin 45 →₀ ℕ))
  rintro ⟨p⟩
  exact ⟨p,rfl⟩

theorem data_surjective : Function.Surjective targetData := by
  intro v
  let p : ℝ[X] := ∑ j : Fin 45, C (v j)*X^j.val
  have hd : p.natDegree ≤ 44 := natDegree_sum_le_of_forall_le _ _ (fun j _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (by omega))
  let x : Target44 := ⟨coefficients p,Submodule.mem_map_of_mem (below_iff.mpr hd)⟩
  have he : targetPoly x = p := unpack_coefficients (hd.trans (by decide))
  refine ⟨x,?_⟩
  funext i
  rw [targetData,he,← lcoeff_apply]
  unfold p
  rw [map_sum,Finset.sum_eq_single i]
  · rw [lcoeff_apply,coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro j _ hj
    rw [lcoeff_apply,coeff_C_mul_X_pow,ite_eq_right (fun h => hj (Fin.ext h.symm))]
  simp

theorem relation_polynomial (p : RationalRelation) :
    IsPoly (fun x => MvPolynomial.aeval (targetData x) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact .const _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.aeval_X]
    exact hp.mul (target_coeff i.val)

theorem relation_nonzero {p : RationalRelation} (hp : p ≠ 0) :
    ∃ x : Target44, MvPolynomial.aeval (targetData x) p ≠ 0 := by
  by_contra! h
  apply hp
  apply MvPolynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
  apply MvPolynomial.funext
  intro v
  obtain ⟨x,rfl⟩ := data_surjective v
  rw [MvPolynomial.eval_map,← MvPolynomial.aeval_def,h,map_zero,map_zero]

theorem independent_ae : ∀ᵐ x ∂(volume : Measure Target44),
    AlgebraicIndependent ℚ (targetData x) := by
  let := countable_relations
  have h : ∀ᵐ x ∂(volume : Measure Target44),
      ∀ p : RationalRelation, MvPolynomial.aeval (targetData x) p = 0 → p = 0 := by
    rw [ae_all_iff]
    intro p
    by_cases hp : p = 0
    · exact ae_of_all _ (fun _ _ => hp)
    obtain ⟨x,hx⟩ := relation_nonzero hp
    exact (polynomial_ae_ne volume (relation_polynomial p) hx).mono (fun _ h₁ h₂ => (h₁ h₂).elim)
  exact h.mono (fun _ hx => algebraicIndependent_iff.mpr hx)

end
end StructureCompetition.PencilSelection
