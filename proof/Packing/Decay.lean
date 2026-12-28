module

public import Packing.Trial

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

open Finset
open scoped BigOperators

variable {N u H L : ℕ} [NeZero N] {ι κ : Type} [Fintype ι] [Fintype κ]
  [Nonempty ι] [Nonempty κ] [NeZero H] {y : κ → ℕ} {z : ℕ → ι → ℕ}

lemma kernel_product (t : ZMod N) (x : ℕ → ι → ℕ) (u : ℕ) :
    Real.exp (-(factorCost H * ∑ j ∈ Finset.range u, gapLoss (x j) t)) ≤
       ∏ j ∈ Finset.range u, kernel H (x j) t := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Finset.sum_range_succ,Finset.prod_range_succ,mul_add,neg_add,Real.exp_add]
    exact mul_le_mul ih (kernel_bound _ _) (Real.exp_pos _).le
      ((Real.exp_pos _).le.trans ih)

variable [NeZero u]

lemma mixed_product (t : ZMod N) (side : ∀ j < u, ∀ k i, y k ≤ z j i)
    (many : factorCost H * u ≤ L) :
    ‖transform N (trial u y z) t‖^L ≤
      ∏ j ∈ Finset.range u, kernel H (jumps y z j) t := by
  let x := jumps y z
  let a := 𝔼 j : Fin u, gapLoss (x j.val) t
  have pos : 0 ≤ a := avg_ge (fun _ => level_loss ..)
  have le : ‖transform N (trial u y z) t‖ ≤ Real.exp (-a) :=
    (mixed_loss t side).trans (by rw [sub_eq_neg_add];exact Real.add_one_le_exp _)
  have eq : ∑ j ∈ Finset.range u, gapLoss (x j) t = (u:ℝ)*a := by
    rw [←Fin.sum_univ_eq_sum_range]
    simpa only [Fintype.card_fin] using
      (Fintype.card_mul_expect (fun j : Fin u => gapLoss (x j.val) t)).symm
  apply (pow_le_pow_left₀ (norm_nonneg _) le L).trans
  rw [←Real.exp_natCast_mul]
  apply le_trans _ (kernel_product t x u)
  rw [Real.exp_le_exp,eq]
  linarith only [mul_le_mul_of_nonneg_right many pos]

theorem mixed_pointwise (t : ZMod N) (side : ∀ j < u, ∀ k i, y k ≤ z j i)
    (many : factorCost H * u ≤ L) :
    ‖transform N (trial u y z) t‖^L ≤ (3/4:ℝ)^L + 4*density H u y (jumps y z) t := by
  have pos : 0 ≤ ∏ j ∈ Finset.range u, kernel H (jumps y z j) t :=
    Finset.prod_nonneg fun _ _ => kernel_nonneg ..
  unfold density
  rcases le_or_gt ‖transform N y t‖ (1/2) with small|large
  · exact (pow_le_pow_left₀ (norm_nonneg _) (Packing.low_bound t u z small) L).trans
      (le_add_of_nonneg_right (by positivity))
  apply (mixed_product t side many).trans
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [←mul_assoc]
  exact le_mul_of_one_le_left pos (by nlinarith only [large])

end
end MultiplicationBudget.Packing
