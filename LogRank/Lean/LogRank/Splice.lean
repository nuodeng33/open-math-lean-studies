module

public import LogRank.RealMenuDet
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm

/-!
A determinant bound for entrywise approximation. The number of rows
of the error matrix needed in every surviving determinant term equals
at least the rank deficit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

open Finset Matrix
variable {n q : ℕ} {ε : ℝ}

def splice (B E : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of (S.piecewise B.row E.row)

theorem splice_det (B E : Matrix (Fin n) (Fin n) ℝ) :
    (B+E).det = ∑ S, (splice B E S).det :=
  Matrix.detRowAlternating.map_add_univ B.row E.row

theorem splice_size {B E : Matrix (Fin n) (Fin n) ℝ} {S : Finset (Fin n)}
    (h : (splice B E S).det ≠ 0) : S.card ≤ B.rank := by
  let L := B.submatrix (Subtype.val : ↥S → Fin n) id
  have he : L.row = (splice B E S).row ∘ (Subtype.val : ↥S → Fin n) := by
    funext i j
    simp [L,splice,Finset.piecewise,i.property]
  have hi : LinearIndependent ℝ L.row := by
    rw [he]
    exact (Matrix.linearIndependent_rows_of_det_ne_zero h).comp _ Subtype.val_injective
  have hr : L.rank = S.card := by
    rw [← Matrix.finrank_span_range_row,finrank_span_eq_card hi,Fintype.card_coe]
  rw [← hr]
  exact B.rank_submatrix_le _ _

theorem det_product_bound (M : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) (h : ∀ i j, |M i j| ≤ w i) :
    |M.det| ≤ (n.factorial : ℝ) * ∏ i, w i := by
  rw [← Matrix.det_transpose,Matrix.det_apply']
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_card_nsmul _ _ (∏ i, w i) ?_).trans
  · simp only [card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,le_refl]
  intro σ _
  have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  simp only [Matrix.transpose_apply,abs_mul,hsign,one_mul,Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => h i (σ i)

theorem splice_estimate {B E : Matrix (Fin n) (Fin n) ℝ}
    (he : ∀ i j, |E i j| ≤ ε) (hb : ∀ i j, |B i j| ≤ 2)
    (hε : 0 ≤ ε) (h1 : ε ≤ 1) (hr : B.rank ≤ q) (S : Finset (Fin n)) :
    |(splice B E S).det| ≤ (n.factorial : ℝ) * (2 ^ n * ε ^ (n-q)) := by
  by_cases hd : (splice B E S).det = 0
  · rw [hd,abs_zero]
    positivity
  have hs := (splice_size hd).trans hr
  let w (i : Fin n) := 2 * (if i ∈ Sᶜ then ε else 1)
  have hw (i j : Fin n) : |splice B E S i j| ≤ w i := by
    by_cases hi : i ∈ S
    · simpa [splice,Finset.piecewise,w,hi] using hb i j
    · simp [splice,Finset.piecewise,w,hi]
      exact (he i j).trans (by linarith)
  apply (det_product_bound _ w hw).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold w
  rw [Finset.prod_mul_distrib, prod_ite_mem univ Sᶜ (fun _ => ε),
    univ_inter, prod_const, prod_const, card_univ, Fintype.card_fin,
    card_compl, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε h1 (by omega)) (by positivity)

theorem determinant_error_bound {B E : Matrix (Fin n) (Fin n) ℝ}
    (he : ∀ i j, |E i j| ≤ ε) (hb : ∀ i j, |B i j| ≤ 2)
    (hε : 0 ≤ ε) (h1 : ε ≤ 1) (hr : B.rank ≤ q) :
    |(B + E).det| ≤ (4 * (n : ℝ)) ^ n * ε ^ (n-q) := by
  rw [splice_det]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_card_nsmul _ _ _ (fun S _ => splice_estimate he hb hε h1 hr S)).trans
  rw [card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hn : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  calc
    _ ≤ (2:ℝ) ^ n * ((n:ℝ)^n * (2^n * ε^(n-q))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (by positivity)) (by positivity)
    _ = _ := by rw [show (4:ℝ) = 2 * 2 by norm_num, mul_pow, mul_pow]; ring

end LogRank
