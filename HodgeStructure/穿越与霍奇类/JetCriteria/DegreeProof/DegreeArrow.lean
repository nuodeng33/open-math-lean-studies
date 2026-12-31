import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! A directional restriction of a normalized augmented minor. -/
namespace DegreeArrow
open AddMonoidAlgebra
open Polynomial Matrix Equiv

variable {k : Type*} [Field k] {r : ℕ}

theorem moves {σ : Perm (Fin (r+1))} (h : σ ≠ 1) :
    ∃ j : Fin r, σ j.succ ≠ j.succ := by
  by_contra! hf
  apply h
  apply Equiv.ext
  intro i
  induction i using Fin.cases with
  | zero =>
    change σ 0 = 0
    obtain ⟨j, hj⟩ := σ.surjective 0
    cases j using Fin.cases with
    | zero => exact hj
    | succ a => exact False.elim (a.succ_ne_zero ((hf a).symm.trans hj))
  | succ j => exact hf j

theorem slope (A : Matrix (Fin (r+1)) (Fin (r+1)) k[X])
    (col : ∀ i, (A i 0).coeff 0 = 0)
    (rest : ∀ i (j : Fin r), (A i j.succ).coeff 0 = if i = j.succ then 1 else 0) :
    A.det.coeff 1 = (A 0 0).coeff 1 := by
  rw [det_apply, finsetSum_coeff, Finset.sum_eq_single 1]
  · simp only [Perm.sign_one, one_smul, Perm.one_apply]
    rw [Fin.prod_univ_succ, mul_coeff_one, coeff_zero_prod]
    simp [col, rest]
  · intro σ _ h
    obtain ⟨j,hj⟩ := moves h
    rw [coeff_smul_apply, Fin.prod_univ_succ, mul_coeff_one, coeff_zero_prod]
    rw [col,zero_mul,zero_add]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [rest, ite_eq_right hj])]
    simp
  · simp

theorem degree (A : Matrix (Fin (r+1)) (Fin (r+1)) k[X]) {δ : ℕ}
    (h : ∀ i j, (A i j).natDegree ≤ δ) :
    A.det.natDegree ≤ (r+1)*δ := by
  rw [det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ δ (fun i _ => h (σ i) i)).trans ?_
  simp

theorem threshold (A : Matrix (Fin (r+1)) (Fin (r+1)) k[X]) {δ d : ℕ}
    (col : ∀ i, (A i 0).coeff 0 = 0)
    (rest : ∀ i (j : Fin r), (A i j.succ).coeff 0 = if i = j.succ then 1 else 0)
    (signal : (A 0 0).coeff 1 ≠ 0)
    (bound : ∀ i j, (A i j).natDegree ≤ δ)
    (vanish : (r+1)*δ < d → A.det.coeff 1 = 0) :
    A.det.coeff 1 ≠ 0 ∧ A.det.natDegree ≤ (r+1)*δ ∧ d ≤ (r+1)*δ := by
  have nonzero : A.det.coeff 1 ≠ 0 := (slope A col rest).symm ▸ signal
  exact ⟨nonzero, degree A bound, Nat.le_of_not_gt fun h => nonzero (vanish h)⟩

end DegreeArrow
