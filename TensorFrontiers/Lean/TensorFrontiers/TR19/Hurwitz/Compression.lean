module

public import TensorFrontiers.TR19.Hurwitz.Isometry
public import TensorFrontiers.TR19.Quaternion.Composition

/-!
# Neighboring orthogonal multiplications give extremal slice norms

An orthogonal multiplication one dimension below the target is enlarged
by a scalar block. One dimension above the target, first normalize the
zeroth slice to the identity, then delete the first row and column.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19

open Pencil Square Hurwitz
open scoped Matrix

variable {k p q : ℕ}

namespace Hurwitz

/-- Normalize any prescribed basis slice by a common right orthogonal factor. -/
theorem normalized (h : OrthMul k q) (i : Fin k) :
    ∃ A : Family k q, (∀ x y, vecSq (y ᵥ* combine A x) = vecSq x * vecSq y) ∧ A i = 1 := by
  obtain ⟨B,hB⟩ := h
  have hrow := gram_of_norm (hB (Pi.single i 1))
  rw [combine_basis, sq_single, one_smul] at hrow
  let A : Family k q := fun j => B j * (B i)ᵀ
  refine ⟨A, ?_, hrow⟩
  intro x y
  have heq : combine A x = combine B x * (B i)ᵀ := by
    simp [A, combine, Finset.sum_mul]
  have hcol : (B i)ᵀ * ((B i)ᵀ)ᵀ = (1 : ℝ) • (1 : Matrix (Fin q) (Fin q) ℝ) := by
    rw [Matrix.transpose_transpose, one_smul]
    exact mul_eq_one_comm.mp hrow
  rw [heq, ← Matrix.vecMul_vecMul, norm_of_gram hcol, one_mul, hB]

private theorem first_entry {A : Family (k + 1) (p + 1)}
    (h : ∀ x y, vecSq (y ᵥ* combine A x) = vecSq x * vecSq y) (h0 : A 0 = 1)
    (i : Fin (k + 1)) : A i 0 0 = if i.val = 0 then 1 else 0 := by
  let R : Matrix (Fin (k + 1)) (Fin (p + 1)) ℝ := Matrix.of fun j l => A j 0 l
  have hR (x : Fin (k + 1) → ℝ) : vecSq (x ᵥ* R) = 1 * vecSq x := by
    have he : x ᵥ* R = combine A x 0 := by
      ext l
      simp [R, Matrix.vecMul, combine, Matrix.sum_apply, dotProduct]
    have hx := h x (Pi.single 0 1)
    rw [Matrix.single_one_vecMul, sq_single, mul_one] at hx
    rw [he, one_mul]
    exact hx
  have hij := congrArg (fun M => M i 0) (gram_of_norm hR)
  change A i 0 ⬝ᵥ A 0 0 = ((1 : ℝ) • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)) i 0 at hij
  rw [h0, one_smul, Matrix.one_apply] at hij
  simpa [dotProduct, Matrix.one_apply] using hij

private def trim (A : Family k (p + 1)) : Family k p :=
  fun i => (A i).submatrix Fin.succ Fin.succ

private theorem trim_control {A : Family k (p + 1)}
    (h : ∀ x y, vecSq (y ᵥ* combine A x) = vecSq x * vecSq y) :
    Controls (trim A) 1 := by
  intro x hx y
  let z := Matrix.vecCons 0 y
  have ht (j : Fin p) :
      (z ᵥ* combine A x) j.succ = (y ᵥ* combine (trim A) x) j := by
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, combine, Matrix.sum_apply, trim, z]
  have hz : vecSq z = vecSq y := by simp [vecSq, z, Fin.sum_univ_succ]
  have he := h x z
  rw [hx, hz] at he
  unfold vecSq at he
  rw [Fin.sum_univ_succ] at he
  simp_rw [ht] at he
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq he

private theorem trim_sq {A : Family k (p + 1)}
    (h : ∀ x y, vecSq (y ᵥ* combine A x) = vecSq x * vecSq y) (i : Fin k) :
    matSq (trim A i) = (p : ℝ) - 1 + (A i 0 0) ^ 2 := by
  have hrow := gram_of_norm (h (Pi.single i 1))
  rw [combine_basis, sq_single] at hrow
  have hcol : (A i)ᵀ * ((A i)ᵀ)ᵀ = (1 : ℝ) • (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) := by
    rw [Matrix.transpose_transpose]
    exact gram_flip hrow
  have hfirst := rows_of_gram hcol 0
  unfold vecSq at hfirst
  rw [Fin.sum_univ_succ] at hfirst
  simp only [Matrix.transpose_apply] at hfirst
  have hj (j : Fin p) : vecSq (trim A i j) = 1 - (A i j.succ 0) ^ 2 := by
    have hr := rows_of_gram hrow j.succ
    unfold vecSq at hr
    rw [Fin.sum_univ_succ, add_comm] at hr
    exact eq_sub_of_add_eq hr
  unfold matSq
  simp_rw [hj, Finset.sum_sub_distrib]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

end Hurwitz

/-- Scalar extension from one dimension below. -/
theorem profile_of_orthMul_pred (hk : 0 < k) (hp : 0 < p) (h : OrthMul k (p - 1)) :
    Profile k p ((p : ℝ) - 1) 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨A,hA⟩ := h
  simpa using (full_profile hA).add (scalar_profile k)

/-- Compression from one dimension above. -/
theorem profile_of_orthMul_succ (hk : 0 < k) (h : OrthMul k (p + 1)) :
    Profile k p ((p : ℝ) - 1) 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨A,hA,h0⟩ := normalized h 0
  refine ⟨trim A, trim_control hA, fun i => ?_⟩
  rw [trim_sq hA, first_entry hA h0]
  split <;> simp

end TensorFrontiers.TR19
