module

public import TensorFrontiers.TR19.Pairing.Product

/-! Append a scalar product beside the paired pencil. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TensorFrontiers.TR19

open Pencil Square Hurwitz
open scoped Matrix

variable {a k p q : ℕ}

namespace Pairing


/-- A scalar block followed by the original matrix. -/
def adjoin (b : ℝ) (A : Matrix (Fin q) (Fin q) ℝ) :
    Matrix (Fin (q+1)) (Fin (q+1)) ℝ :=
  Matrix.of (Matrix.vecCons (Matrix.vecCons b 0) (fun i => Matrix.vecCons 0 (A i)))

theorem adjoin_sq (b : ℝ) (A : Matrix (Fin q) (Fin q) ℝ) :
    matSq (adjoin b A) = b ^ 2 + matSq A := by
  simp [adjoin, matSq, vecSq, Fin.sum_univ_succ]

theorem adjoin_combine (b : Fin k → ℝ) (A : Family k q) (u : Fin k → ℝ) :
    combine (fun i => adjoin (b i) (A i)) u = adjoin (u ⬝ᵥ b) (combine A u) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [combine, adjoin, Matrix.sum_apply, dotProduct]

theorem bound_adjoin {A : Matrix (Fin q) (Fin q) ℝ} {b : ℝ}
    (hb : b ^ 2 ≤ 1) (h : Bound A 1) : Bound (adjoin b A) 1 := by
  intro y
  let z := fun i : Fin q => y i.succ
  have htail (j : Fin q) : (y ᵥ* adjoin b A) j.succ = (z ᵥ* A) j := by
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, adjoin, z]
  have hzero : (y ᵥ* adjoin b A) 0 = y 0 * b := by
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, adjoin]
  have he := h z
  rw [one_mul] at he
  rw [one_mul]
  unfold vecSq
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, hzero, mul_pow]
  simp_rw [htail]
  exact add_le_add (mul_le_of_le_one_right (sq_nonneg _) hb) he

theorem witness_of_prev (h : OrthMul k q) : Witness k k (q + 1) := by
  obtain ⟨R,hR⟩ := h
  let d (i j : Fin k) : ℝ := if i = j then 1 else 0
  let M : Fin k → Family k (q+1) := fun i j => adjoin (d i j) (paired R i j)
  refine ⟨M, ?_, ?_⟩
  · intro u hu v hv
    have he : blend M u = fun j => adjoin (u j) (blend (paired R) u j) := by
      funext j
      have hs : u ⬝ᵥ (fun i => d i j) = u j := by simp [dotProduct, d]
      have he' := adjoin_combine (fun i => d i j) (fun i => paired R i j) u
      rw [hs] at he'
      exact he'
    rw [he, adjoin_combine]
    apply bound_adjoin
    · have hcs : (v ⬝ᵥ u) ^ 2 ≤ vecSq v * vecSq u :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v u
      simpa [hv,hu] using hcs
    · intro y
      rw [paired_norm hR u hu, hv]
  · intro i
    have hfull (j : Fin k) : matSq (paired R i j) = (q : ℝ) := by
      have hr := rows_of_gram (gram_of_norm (paired_basis hR i j))
      simp [matSq, hr]
    have he (j : Fin k) : matSq (M i j) = (q : ℝ) + d i j := by
      rw [show M i j = adjoin (d i j) (paired R i j) from rfl, adjoin_sq, hfull]
      unfold d
      split <;> simp [add_comm]
    simp [weight, he, d, Finset.sum_add_distrib]

theorem witness_of_pred (hp : 0 < p) (h : OrthMul k (p - 1)) : Witness k k p := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  exact witness_of_prev h

end Pairing

end TensorFrontiers.TR19
