module

public import FixedXC.AnchorDefs

/-! The ordered three-term relation, including singular choices of the common rows. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace FixedXC

open Matrix
variable {r : ℕ}

/-- Evaluation of a determinant at one varying row is a linear form. -/
def rowForm (A : Matrix (Fin r) (Fin r) ℝ) (p : Fin r) : Row r →ₗ[ℝ] ℝ where
  toFun x := (A.updateRow p x).det
  map_add' := det_updateRow_add A p
  map_smul' := det_updateRow_smul A p

theorem rowForm_apply (A : Matrix (Fin r) (Fin r) ℝ) (p : Fin r) (x : Row r) :
    rowForm A p x = (A.updateRow p x).det := rfl

/-- Cramer's identity, applied before division so that no nonsingularity is assumed. -/
theorem cramer_evaluation (A : Matrix (Fin r) (Fin r) ℝ) (x : Row r) (f : Row r →ₗ[ℝ] ℝ) :
    A.det * f x = ∑ i, (A.updateRow i x).det * f (A i) := by
  have h := mulVec_cramer Aᵀ x
  rw [mulVec_transpose, vecMul_eq_sum, det_transpose] at h
  simpa only [map_sum, map_smul, cramer_transpose_apply, smul_eq_mul] using
    (congrArg f h).symm

theorem minor_update (p q : Fin r) (H : Fin r → Row r) (x y : Row r) :
    minor p q H x y = (((Matrix.of H).updateRow p x).updateRow q y).det := rfl

theorem minor_update_flip {p q : Fin r} (hpq : p ≠ q) (H : Fin r → Row r) (x y : Row r) :
    minor p q H x y = (((Matrix.of H).updateRow q y).updateRow p x).det := by
  rw [minor_update, updateRow_comm _ hpq]

/-- Plücker's relation in two specified slots of an otherwise fixed matrix. -/
theorem plucker {p q : Fin r} (hpq : p ≠ q) (H : Fin r → Row r) (a b c d : Row r) :
    minor p q H a c * minor p q H b d =
      minor p q H a b * minor p q H c d + minor p q H a d * minor p q H b c := by
  let A := ((Matrix.of H).updateRow p a).updateRow q c
  let f := rowForm ((Matrix.of H).updateRow q d) p
  have hf : ∀ x, f x = minor p q H x d := fun x ↦ (minor_update_flip hpq H x d).symm
  have hz : ∀ i, i ≠ p → i ≠ q → f (A i) = 0 := by
    intro i hip hiq
    have hi : A i = ((Matrix.of H).updateRow q d) i := by
      simp [A, hiq, hip]
    rw [hi]
    exact det_updateRow_eq_zero hip
  have hs : ∑ i, (A.updateRow i b).det * f (A i) =
      (A.updateRow p b).det * f (A p) + (A.updateRow q b).det * f (A q) := by
    trans ∑ i ∈ ({p, q} : Finset (Fin r)), (A.updateRow i b).det * f (A i)
    swap
    · exact Finset.sum_pair hpq
    apply (Finset.sum_subset (Finset.subset_univ _ ) ?_).symm
    intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [hz i hi.1 hi.2, mul_zero]
  have h := cramer_evaluation A b f
  rw [hs, hf, hf, hf] at h
  have hap : A p = a := by simp [A, hpq]
  have haq : A q = c := by simp [A]
  have hab : (A.updateRow q b).det = minor p q H a b := by
    rw [minor_update]
    simp [A]
  have hbc : (A.updateRow p b).det = minor p q H b c := by
    rw [minor_update_flip hpq]
    unfold A
    rw [updateRow_comm _ hpq a c, updateRow_idem]
  rw [hap, haq, hab, hbc, add_comm, mul_comm (minor p q H b c)] at h
  exact h

end FixedXC
