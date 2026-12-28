module

public import LogRank.JetUnits

/-! Simultaneous concatenation in the two tensor factors costs at most d+1 in norm. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

theorem pairMerge_nonneg (u : Duo Z d) (p : Duo Z d × Duo Z d) :
    0 ≤ pairMerge Z d u p := mul_nonneg (merge_nonneg _ _) (merge_nonneg _ _)

variable [Fintype Z]

theorem pairMerge_col (p : Duo Z d × Duo Z d) :
    ∑ u, pairMerge Z d u p ≤ 1 := by
  have he : (∑ u, pairMerge Z d u p) =
      (∑ a, merge Z d a (p.1.1,p.2.1)) * (∑ b, merge Z d b (p.1.2,p.2.2)) := by
    rw [Finset.sum_mul_sum,Fintype.sum_prod_type]
    rfl
  rw [he]
  exact (mul_le_mul (merge_col _) (merge_col _)
    (sum_nonneg (fun _ _ => merge_nonneg _ _)) zero_le_one).trans_eq (one_mul 1)

def rearrange (I : Type) : ((I × I) × (I × I)) ≃ ((I × I) × (I × I)) where
  toFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  invFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem pairMerge_row (u : Duo Z d) :
    ∑ p, pairMerge Z d u p ≤ ((d:ℝ)+1)^2 := by
  have he : (∑ p, pairMerge Z d u p) =
      (∑ a, merge Z d u.1 a) * (∑ b, merge Z d u.2 b) := by
    rw [Finset.sum_mul_sum,← Fintype.sum_prod_type'
      (fun a b => merge Z d u.1 a * merge Z d u.2 b)]
    exact Equiv.sum_comp (rearrange (Key Z d))
      (fun p => merge Z d u.1 p.1 * merge Z d u.2 p.2)
  rw [he,sq]
  exact mul_le_mul (merge_row _) (merge_row _)
    (sum_nonneg (fun _ _ => merge_nonneg _ _)) (by positivity)

theorem pairMerge_bound (x : Duo Z d × Duo Z d → ℝ) :
    test (pairMerge Z d) x ≤ ((d:ℝ)+1)^2 * (x ⬝ᵥ x) := by
  simpa only [mul_one] using schur_test pairMerge_nonneg pairMerge_row pairMerge_col
    (by positivity) x

theorem pairMerge_transpose_bound (x : Duo Z d → ℝ) :
    test (pairMerge Z d)ᵀ x ≤ ((d:ℝ)+1)^2 * (x ⬝ᵥ x) := by
  simpa only [mul_one] using schur_transpose pairMerge_nonneg pairMerge_row pairMerge_col
    (by norm_num) x

end LogRank.Jet
