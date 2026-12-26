module

public import TensorFrontiers.TR19.Pairing.Product

/-! Remove one row and the matching column from the paired pencil. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TensorFrontiers.TR19

open Pencil Square Hurwitz
open scoped Matrix

variable {a k p q : ℕ}

namespace Pairing


def remove (A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :
    Matrix (Fin p) (Fin p) ℝ := A.submatrix Fin.succ Fin.succ

theorem remove_combine (A : Family k (p + 1)) (v : Fin k → ℝ) :
    combine (fun j => remove (A j)) v = remove (combine A v) := by
  ext i j
  simp [combine, remove, Matrix.sum_apply]

theorem bound_remove {A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (h : Bound A 1) : Bound (remove A) 1 := by
  intro y
  let z := Matrix.vecCons 0 y
  have htail (j : Fin p) : (z ᵥ* A) j.succ = (y ᵥ* remove A) j := by
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, remove, z]
  have hz : vecSq z = vecSq y := by simp [vecSq, z, Fin.sum_univ_succ]
  have he := h z
  rw [hz] at he
  unfold vecSq at he
  rw [Fin.sum_univ_succ] at he
  simp_rw [htail] at he
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans he

/-- Subtract the lengths of a row and a column and restore their common
entry once. -/
theorem remove_sq {A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (h : ∀ y, vecSq (y ᵥ* A) = 1 * vecSq y) :
    matSq (remove A) = (p : ℝ) - 1 + (A 0 0) ^ 2 := by
  have hrow := gram_of_norm h
  have hcol : Aᵀ * (Aᵀ)ᵀ = (1 : ℝ) •
      (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) := by
    rw [Matrix.transpose_transpose]
    exact gram_flip hrow
  have hfirst := rows_of_gram hcol 0
  unfold vecSq at hfirst
  rw [Fin.sum_univ_succ] at hfirst
  simp only [Matrix.transpose_apply] at hfirst
  have hj (j : Fin p) : vecSq (remove A j) = 1 - (A j.succ 0) ^ 2 := by
    have hr := rows_of_gram hrow j.succ
    unfold vecSq at hr
    rw [Fin.sum_univ_succ, add_comm] at hr
    exact eq_sub_of_add_eq hr
  unfold matSq
  simp_rw [hj, Finset.sum_sub_distrib]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

theorem witness_of_succ (h : OrthMul k (p + 1)) : Witness k k p := by
  obtain ⟨R,hR⟩ := h
  let M : Fin k → Family k p := fun i j => remove (paired R i j)
  refine ⟨M, ?_, ?_⟩
  · intro u hu v hv
    have he : blend M u = fun j => remove (blend (paired R) u j) := by
      funext j
      exact remove_combine (fun i => paired R i j) u
    rw [he, remove_combine]
    apply bound_remove
    intro y
    rw [paired_norm hR u hu, hv]
  · intro i
    have he (j : Fin k) :
        matSq (M i j) = (p : ℝ) - 1 + if i = j then 1 else 0 := by
      unfold M
      rw [remove_sq (paired_basis hR i j), paired_diag hR]
      split <;> simp
    simp [weight, he, Finset.sum_add_distrib, mul_sub]

end Pairing

end TensorFrontiers.TR19
