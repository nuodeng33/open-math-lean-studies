module

public import LogRank.Hadamard
public import LogRank.TubeBuckets
public import LogRank.Growth

/-!
A Boolean table whose rows are all within Euclidean distance 1/4
of a q-dimensional subspace has rank at most q times a logarithm.
Only minor selection and a determinant bound are needed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank
open Finset

variable {X Y : Type} {r b n q : ℕ}

theorem tube_minor_cap {M B : Matrix (Fin n) (Fin n) ℝ} (hn : 0 < n)
    (hm : ∀ i j, M i j = 0 ∨ M i j = 1) (hb : B.rank ≤ q)
    (he : ∑ i, ∑ j, (M i j - B i j)^2 ≤ (n:ℝ)/16) (hd : M.det ≠ 0) :
    3*n ≤ q * (height n + 4) := by
  by_cases hq : q ≤ n
  · have h := (one_le_pow₀ (RealMenu.boolean_det_ge_one _ hm hd)).trans
      (squared_det_bound_small hn hq hm hb he)
    rw [one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul] at h
    have ht : (8:ℝ)^(n-q) ≤ (2*(n:ℝ))^q := by
      rw [show (16:ℝ)*n = 8*(2*(n:ℝ)) by ring, mul_pow] at h
      apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (2*(n:ℝ))^(n-q))
      rwa [← pow_add, Nat.add_sub_of_le hq]
    have hn2 : 2*(n:ℝ) ≤ 2 ^ (height n + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (lt_two_height n).le)
        (by norm_num)
    have h8 := ht.trans (pow_le_pow_left₀ (by positivity) hn2 q)
    rw [show (8:ℝ) = 2^3 by norm_num, ← pow_mul, ← pow_mul] at h8
    have := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp h8
    rw [mul_comm (height n + 1), mul_add, mul_one] at this
    rw [mul_add]
    omega
  · rw [mul_add]
    omega

theorem small_tube_rank [Fintype X] [Fintype Y] {M L : Matrix X Y ℝ}
    (hY : Fintype.card Y ≤ r) (hm : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hl : L.rank ≤ q) (he : ∀ x, ∑ i, (M x i - L x i)^2 ≤ 1/16) :
    3 * M.rank ≤ q * (height r + 4) := by
  by_cases hn : 0 < M.rank
  · obtain ⟨u,hu,_⟩ := code_columns M.transpose
    let e := (Fin.castOrderIso (Matrix.rank_transpose M)).symm.toEquiv
    let a := e.toEmbedding.trans u
    have hi : LinearIndependent ℝ (M.row ∘ a) := hu.comp e e.injective
    obtain ⟨c,hc⟩ := RealMenu.coordinates _ hi
    have hd : (M.submatrix a c).det ≠ 0 := hc
    have hr : M.rank ≤ r := M.rank_le_card_width.trans hY
    have hb := (L.rank_submatrix_le a c).trans hl
    have hs (i : Fin M.rank) :
        ∑ j, (M (a i) (c j)-L (a i) (c j))^2 ≤ 1/16 := by
      let w := fun j => (M (a i) j - L (a i) j)^2
      have hv := Finset.sum_le_sum_of_subset_of_nonneg (f := w)
        (Finset.subset_univ (Finset.univ.map c)) (fun _ _ _ => sq_nonneg _)
      rw [Finset.sum_map] at hv
      exact hv.trans (he (a i))
    refine le_trans (tube_minor_cap (M := M.submatrix a c) hn
      (fun i j => hm (a i) (c j)) hb ?_ hd) ?_
    · exact (Finset.sum_le_sum (fun i _ => hs i)).trans (by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; exact le_of_eq (by ring))
    · exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (height_mono hr) _)
  · omega

end LogRank
