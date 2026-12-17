module

public import ShiftedTriangular

@[expose] public section

/-! A single exactly checked terminal Krylov vector certifies the full
spectrum of a genuine coalescent Euler matrix. No characteristic
interpolation in the algebraic parameter is required. -/
open Matrix Polynomial
open scoped BigOperators

namespace IE28
noncomputable section

def reverseKrylov {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j =>
  (A^(n-j.val)) i (Fin.last n)

theorem reverseKrylov_det_ne_zero {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hA : upperBand 1 A)
    (hE : ∀ i j, i.val+1 = j.val → A i j = j.val) :
    (reverseKrylov A).det ≠ 0 := by
  have hT : (reverseKrylov A).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have h : i < j := hij
    unfold reverseKrylov
    have H := upperBand_pow hA (n-j.val)
    have he : (i.val : ℤ) + ((n-j.val : ℕ) : ℤ)*1 < (Fin.last n).val := by
      have hh : i.val < j.val := h
      have hy := j.isLt
      simp only [Fin.val_last]
      omega
    exact H i _ he
  rw [Matrix.det_of_lowerTriangular _ hT]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  unfold reverseKrylov
  have H := hessenberg_superdiag_power hA hE (n-i.val) i (Fin.last n) (by have := i.isLt; simp; omega)
  rw [H]
  exact_mod_cast (Nat.descFactorial_pos.mpr (Nat.sub_le n i.val)).ne'

theorem hessenberg_nilpotent_from_last_column {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hA : upperBand 1 A)
    (hE : ∀ i j, i.val+1 = j.val → A i j = j.val)
    (h : ∀ i, (A^(n+1)) i (Fin.last n) = 0) : A^(n+1) = 0 := by
  let T := reverseKrylov A
  have hD : IsUnit T.det := isUnit_iff_ne_zero.mpr (reverseKrylov_det_ne_zero A hA hE)
  have hM : A^(n+1) * T = 0 := by
    ext i j : 1
    change (∑ a, (A^(n+1)) i a*(A^(n-j.val)) a (Fin.last n)) = 0
    change (A^(n+1)*A^(n-j.val)) i (Fin.last n) = 0
    rw [← pow_add,add_comm (n+1) (n-j.val),pow_add,Matrix.mul_apply]
    exact Finset.sum_eq_zero (fun a _ => by rw [h a,mul_zero])
  calc
    A^(n+1) = (A^(n+1))*T*T⁻¹ := (Matrix.mul_nonsing_inv_cancel_right (A := T) _ hD).symm
    _ = 0 := by rw [hM,Matrix.zero_mul]

theorem shiftedCollision_terminal_spectrum {n : ℕ} (g : Fin (n+1) → ℝ) (hg : g 0 = 1)
    (ρ : ℝ) (h : ∀ i,
      ((shiftedCollision g - ρ • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ))^(n+1)) i (Fin.last n) = 0) :
    (shiftedCollision g).charpoly = (X-C ρ)^(n+1) := by
  let A := shiftedCollision g - ρ • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
  have hB : upperBand 1 A := by
    intro i j hij
    have hi : i ≠ j := by intro he; subst j; omega
    simp [A,Matrix.one_apply_ne hi,shiftedCollision_band g i j hij]
  have hE (i j : Fin (n+1)) (he : i.val+1=j.val) : A i j = j.val := by
    have hi : i ≠ j := by intro hi; subst j; omega
    simp [A,Matrix.one_apply_ne hi,shiftedCollision_superdiag g hg i j he]
  have hZ : A^(n+1) = 0 := hessenberg_nilpotent_from_last_column A hB hE h
  have H := sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent
    (⟨n+1,hZ⟩ : IsNilpotent A)).eq_zero
  have hS : shiftedCollision g = A + scalar (Fin (n+1)) ρ := by
    ext i j : 1
    by_cases e : i = j <;> simp [A,Matrix.scalar,e]
  rw [hS,← sub_neg_eq_add,← map_neg,Matrix.charpoly_sub_scalar,H,Fintype.card_fin]
  simp [sub_eq_add_neg]

#print axioms IE28.shiftedCollision_terminal_spectrum

end
end IE28
