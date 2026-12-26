module

public import TensorFrontiers.TR19.Quaternion.Blocks

/-!
# Compressing a normed multiplication

A norm-preserving multiplication supplies a full block. If its first
output is the dot product, restricting both matrix axes to the remaining
coordinates gives a block with one full slice and all other slices deficient
by one. The proof only uses the two indicated identities of the multiplication.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19.Square

open Pencil
open scoped Matrix

variable {m k : ℕ}

private theorem single_sq (i : Fin m) : vecSq (Pi.single i (1 : ℝ)) = 1 := by
  simp [vecSq, Pi.single_apply]

private theorem combine_single (A : Family k m) (i : Fin k) :
    combine A (Pi.single i 1) = A i := by
  simp [combine, Pi.single_apply, ite_smul]

/-- Each row of each basis slice has length one. -/
private theorem row_sq {A : Family k m}
    (h : ∀ v x, vecSq (x ᵥ* combine A v) = vecSq v * vecSq x) (i : Fin k) (j : Fin m) :
    vecSq (A i j) = 1 := by
  have he := h (Pi.single i 1) (Pi.single j 1)
  rw [combine_single, Matrix.single_one_vecMul, single_sq, single_sq, one_mul] at he
  exact he

theorem full_profile {A : Family k m}
    (h : ∀ v x, vecSq (x ᵥ* combine A v) = vecSq v * vecSq x) :
    Profile k m m 0 := by
  refine ⟨A, ?_, ?_⟩
  · intro v hv x
    rw [h, hv]
  · intro i
    simp [matSq, row_sq h]

private def compress (A : Family k (m + 1)) : Family k m :=
  fun i => (A i).submatrix Fin.succ Fin.succ

private theorem controls_compress {A : Family k (m + 1)} (h : Controls A 1) :
    Controls (compress A) 1 := by
  intro v hv x
  let y := Matrix.vecCons 0 x
  have htail (j : Fin m) :
      (y ᵥ* combine A v) j.succ = (x ᵥ* combine (compress A) v) j := by
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, combine, Matrix.sum_apply,
      compress, y]
  have hy : vecSq y = vecSq x := by simp [vecSq, y, Fin.sum_univ_succ]
  have hbound := h v hv y
  rw [hy] at hbound
  unfold vecSq at hbound
  rw [Fin.sum_univ_succ] at hbound
  simp_rw [htail] at hbound
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans hbound

private theorem compressed_row {A : Family (m + 1) (m + 1)}
    (h : ∀ v x, vecSq (x ᵥ* combine A v) = vecSq v * vecSq x)
    (hd : ∀ i j, A i j 0 = (Pi.single i 1 : Fin (m + 1) → ℝ) j)
    (i : Fin (m + 1)) (j : Fin m) :
    vecSq (compress A i j) = 1 - ((Pi.single i 1 : Fin (m + 1) → ℝ) j.succ) ^ 2 := by
  have hj := row_sq h i j.succ
  unfold vecSq at hj
  rw [Fin.sum_univ_succ, hd, add_comm] at hj
  exact eq_sub_of_add_eq hj

theorem compressed_profile {A : Family (m + 1) (m + 1)}
    (h : ∀ v x, vecSq (x ᵥ* combine A v) = vecSq v * vecSq x)
    (hd : ∀ i j, A i j 0 = (Pi.single i 1 : Fin (m + 1) → ℝ) j) :
    Profile (m + 1) m ((m : ℝ) - 1) 1 := by
  have hctrl : Controls A 1 := by
    intro v hv x
    rw [h, hv]
  refine ⟨compress A, controls_compress hctrl, ?_⟩
  intro i
  unfold matSq
  simp_rw [compressed_row h hd, Finset.sum_sub_distrib]
  cases i using Fin.cases with
  | zero => simp
  | succ i => simp [Pi.single_apply]

/-- A one-dimensional block uses only the first scalar coefficient. -/
theorem scalar_profile (k : ℕ) : Profile (k + 1) 1 0 1 := by
  let A : Family (k + 1) 1 := Matrix.vecCons 1 0
  refine ⟨A, ?_, ?_⟩
  · intro v hv x
    have hle : v 0 ^ 2 ≤ vecSq v :=
      Finset.single_le_sum (f := fun j => (v j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
    have h := mul_le_mul_of_nonneg_right (hle.trans_eq hv) (sq_nonneg (x 0))
    have hc : combine A v = v 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      simp [combine, A, Fin.sum_univ_succ]
    rw [hc, Matrix.vecMul_smul, Matrix.vecMul_one, vecSq_smul]
    simpa [vecSq] using h
  · intro i
    cases i using Fin.cases <;> simp [A, matSq, vecSq]

end TensorFrontiers.TR19.Square
