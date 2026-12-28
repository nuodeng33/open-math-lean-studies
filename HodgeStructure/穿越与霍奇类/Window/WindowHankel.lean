import WindowCore
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank

open Matrix
open scoped Classical
noncomputable section
namespace OrderWindow

variable {K : Type*} [Field K] {n : ℕ}

/-- Hankel matrix indexed by *measurement orders*, not by words. -/
def table (y : ℕ → K) (b n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => y (b + i.val + j.val)

theorem full_rank {A : Matrix (Fin n) (Fin n) K} (ha : A.det ≠ 0) : A.rank = n := by
  have h := Matrix.rank_mul_eq_left_of_det_ne_zero A (1 : Matrix (Fin n) (Fin n) K) ha
  simpa only [Matrix.one_mul, Matrix.rank_one, Fintype.card_fin] using h

/-- Every translate of the minimal Hankel block of a finite power sum is invertible. -/
theorem spectral_rank (s : Finset K) (h0 : 0 ∉ s) (w : K → K) (hw : ∀ x ∈ s, w x ≠ 0)
    (b : ℕ) :
    (table (fun t => ∑ x ∈ s, w x*x^t) b s.card).rank = s.card := by
  let e := s.equivFin.symm
  let v := fun i : Fin s.card => (e i).val
  let D := fun i : Fin s.card => w (v i) * v i ^ b
  have hd : ∀ i, D i ≠ 0 := by
    intro i
    have hvi : v i ∈ s := (e i).property
    exact mul_ne_zero (hw _ hvi) (pow_ne_zero _ (fun h => h0 (h ▸ hvi)))
  have hinj : Function.Injective v := Subtype.val_injective.comp e.injective
  have hdet := det_vandermonde_ne_zero_iff.mpr hinj
  have eh : table (fun t => ∑ x ∈ s, w x*x^t) b s.card =
      (vandermonde v)ᵀ * (diagonal D * vandermonde v) := by
    ext i j
    rw [table, Matrix.of_apply, ← Finset.sum_coe_sort, Matrix.mul_apply]
    symm
    refine Fintype.sum_equiv e _ _ ?_
    intro l
    rw [Matrix.diagonal_mul, Matrix.transpose_apply, vandermonde_apply, vandermonde_apply]
    change v l ^ i.val * (w (v l) * v l ^ b * v l ^ j.val) =
      w (v l) * v l ^ (b + i.val + j.val)
    simp only [pow_add]
    ring
  apply full_rank
  rw [eh, det_mul, det_mul, det_transpose, det_diagonal]
  exact mul_ne_zero hdet (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hd i) hdet)

/-- Last nonzero order n. Reversing columns produces a triangular matrix. -/
theorem terminal_rank (y : ℕ → K) (hn : y n ≠ 0) (hz : ∀ j, n < j → y j = 0) :
    (table y 1 n).rank = n := by
  let M := (table y 1 n).submatrix (Equiv.refl (Fin n)) Fin.revPerm
  have entry (i j : Fin n) : M i j = y (1 + i.val + (n - (j.val + 1))) := by
    change y (1 + i.val + j.rev.val) = _
    rw [Fin.val_rev]
  have hu : M.IsUpperTriangular := by
    intro i j h
    rw [entry]
    apply hz
    change j.val < i.val at h
    omega
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hu, Finset.prod_ne_zero_iff]
    intro i _
    rw [entry,show 1 + i.val + (n - (i.val + 1)) = n by omega]
    exact hn
  rw [← Matrix.rank_submatrix _ (Equiv.refl (Fin n)) Fin.revPerm]
  exact full_rank hdet

/-- A factorization through k states has a rank cost, even without any
    recurrence hypothesis on the two factors. -/
theorem terminal_factor {y : ℕ → K} (hn : y n ≠ 0) (hz : ∀ j, n < j → y j = 0)
    {k : ℕ} (L : Matrix (Fin n) (Fin k) K) (R : Matrix (Fin k) (Fin n) K)
    (h : table y 1 n = L * R) : n ≤ k := by
  have hr := terminal_rank y hn hz
  rw [h] at hr
  simpa only [hr, Fintype.card_fin] using
    (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)

/-- The obstruction is already finite. The zero block starts immediately
    after the terminal observation. -/
theorem terminal_no_modes {y : ℕ → K} (hn : y n ≠ 0) (hz : ∀ j, n < j → y j = 0)
    (s : Finset K) (h0 : 0 ∉ s) (w : K → K) :
    ¬ ∀ j ≤ s.card, y (n+j) = ∑ x ∈ s, w x*x^(n+j) := by
  intro h
  have hh : ∀ j < s.card, (∑ x ∈ s, w x*x^(n+1+j)) = 0 := by
    intro j hj
    rw [show n+1+j=n+(1+j) by omega, ← h _ (by omega)]
    exact hz _ (by omega)
  have ht := h 0 (Nat.zero_le _)
  rw [add_zero] at ht
  exact hn (ht.trans (backward s h0 w (n+1) hh n))

end OrderWindow
end
