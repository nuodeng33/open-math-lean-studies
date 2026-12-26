module

public import TensorFrontiers.TR19.Hurwitz.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Gram matrices of orthogonal multiplications

A contractive matrix with maximal row lengths has zero off-diagonal row
inner products. This provides a convenient bridge between norm identities
and matrix multiplication identities.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19.Hurwitz

open Pencil Square
open scoped Matrix

variable {k q : ℕ}

theorem sq_single (i : Fin k) : vecSq (Pi.single i (1 : ℝ)) = 1 := by
  simp [vecSq, Pi.single_apply]

theorem combine_basis (A : Family k q) (i : Fin k) :
    combine A (Pi.single i 1) = A i := by
  simp [combine, Pi.single_apply, ite_smul]

theorem combine_add (A : Family k q) (v w : Fin k → ℝ) :
    combine A (v + w) = combine A v + combine A w := by
  simp [combine, add_smul, Finset.sum_add_distrib]

theorem combine_smul (A : Family k q) (t : ℝ) (v : Fin k → ℝ) :
    combine A (t • v) = t • combine A v := by
  simp [combine, Finset.smul_sum, smul_smul]

private theorem sq_add (v w : Fin q → ℝ) :
    vecSq (v + w) = vecSq v + vecSq w + 2 * (v ⬝ᵥ w) := by
  rw [← dot_self, add_dotProduct, dotProduct_add, dotProduct_add, dot_self, dot_self,
    dotProduct_comm w v]
  ring

private theorem sq_sub (v w : Fin q → ℝ) :
    vecSq (v - w) = vecSq v + vecSq w - 2 * (v ⬝ᵥ w) := by
  rw [← dot_self, sub_dotProduct, dotProduct_sub, dotProduct_sub, dot_self, dot_self,
    dotProduct_comm w v]
  ring

theorem gram_of_rows {M : Matrix (Fin k) (Fin q) ℝ} {c : ℝ} (h : Bound M c)
    (hs : ∀ i, vecSq (M i) = c) : M * Mᵀ = c • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  ext i j
  change M i ⬝ᵥ M j = _
  by_cases hij : i = j
  · subst j
    simp [dot_self, hs]
  rw [Matrix.smul_apply, Matrix.one_apply, ite_eq_right hij, smul_zero]
  have hadd := h (Pi.single i 1 + Pi.single j 1)
  have hsub := h (Pi.single i 1 - Pi.single j 1)
  rw [Matrix.add_vecMul, Matrix.single_one_vecMul, Matrix.single_one_vecMul,
    sq_add, sq_add] at hadd
  rw [Matrix.sub_vecMul, Matrix.single_one_vecMul, Matrix.single_one_vecMul,
    sq_sub, sq_sub] at hsub
  simp only [Matrix.row, hs, sq_single, single_one_dotProduct, Pi.single_apply,
    ite_eq_right hij] at hadd hsub
  linarith

theorem norm_of_gram {M : Matrix (Fin k) (Fin q) ℝ} {c : ℝ}
    (h : M * Mᵀ = c • (1 : Matrix (Fin k) (Fin k) ℝ)) (x : Fin k → ℝ) :
    vecSq (x ᵥ* M) = c * vecSq x := by
  rw [← dot_self, ← Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
    h, Matrix.vecMul_smul, Matrix.vecMul_one, dotProduct_smul, smul_eq_mul, dot_self]

theorem rows_of_gram {M : Matrix (Fin k) (Fin q) ℝ} {c : ℝ}
    (h : M * Mᵀ = c • (1 : Matrix (Fin k) (Fin k) ℝ)) (i : Fin k) :
    vecSq (M i) = c := by
  have he := norm_of_gram h (Pi.single i 1)
  rw [Matrix.single_one_vecMul, sq_single, mul_one] at he
  exact he

theorem gram_of_norm {M : Matrix (Fin k) (Fin q) ℝ} {c : ℝ}
    (h : ∀ x, vecSq (x ᵥ* M) = c * vecSq x) :
    M * Mᵀ = c • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  apply gram_of_rows (fun x => (h x).le)
  intro i
  have he := h (Pi.single i 1)
  rw [Matrix.single_one_vecMul, sq_single, mul_one] at he
  exact he

theorem gram_flip {M : Matrix (Fin q) (Fin q) ℝ} {c : ℝ}
    (h : M * Mᵀ = c • (1 : Matrix (Fin q) (Fin q) ℝ)) :
    Mᵀ * M = c • (1 : Matrix (Fin q) (Fin q) ℝ) := by
  by_cases hc : c = 0
  · have hz : M = 0 := by
      ext i j
      have hi := rows_of_gram h i
      have hj : M i j ^ 2 ≤ vecSq (M i) :=
        Finset.single_le_sum (f := fun a => M i a ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ j)
      rw [hi, hc] at hj
      exact sq_eq_zero_iff.mp (le_antisymm hj (sq_nonneg _))
    simp [hz, hc]
  · have hu : (c⁻¹ • M) * Mᵀ = 1 := by
      rw [Matrix.smul_mul, h, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hv := mul_eq_one_comm.mp hu
    rw [Matrix.mul_smul] at hv
    rw [← hv, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- A linear family satisfying a Gram identity determines its slices at the basis vectors. -/
theorem of_linear (f : (Fin k → ℝ) →ₗ[ℝ] Matrix (Fin q) (Fin q) ℝ)
    (h : ∀ x, f x * (f x)ᵀ = vecSq x • (1 : Matrix (Fin q) (Fin q) ℝ)) :
    OrthMul k q := by
  let A : Family k q := fun i => f (Pi.single i 1)
  have he (x : Fin k → ℝ) : combine A x = f x := by
    unfold combine A
    simp_rw [← map_smul f, ← map_sum]
    congr 1
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨A, fun x y => ?_⟩
  rw [he]
  exact norm_of_gram (h x) y

end TensorFrontiers.TR19.Hurwitz
