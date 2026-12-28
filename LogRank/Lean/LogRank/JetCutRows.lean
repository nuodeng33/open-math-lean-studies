module

public import LogRank.JetHeads

/-! The unshuffle operator and its transpose have squared norm at most 4^d. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable [Fintype Z]

theorem split_total (d : ℕ) (u v : List Z) :
    (∑ w : Key Z d, splitSum w.val (hits u v)) ≤ (2:ℝ)^d := by
  induction d generalizing u v with
  | zero =>
    rw [key_sum_zero,pow_zero]
    change hits u v [] [] ≤ 1
    unfold hits
    split <;> norm_num
  | succ d ih =>
    rw [key_sum_succ]
    change hits u v [] [] +
      (∑ z : Z, ∑ w : Key Z d, splitSum (z :: w.val) (hits u v)) ≤ _
    by_cases h : [] = u ∧ [] = v
    · obtain ⟨rfl,rfl⟩ := h
      have he : hits ([] : List Z) [] [] [] = 1 := ite_eq_left ⟨rfl,rfl⟩
      simp only [splitSum,head_flip,head_left_nil,he,sum_const_zero,add_zero]
      exact one_le_pow₀ (by norm_num)
    rw [show hits u v [] [] = 0 from ite_eq_right h,zero_add,pow_succ,mul_two]
    simp only [splitSum,head_flip,sum_add_distrib]
    exact add_le_add (head_estimate u v ih) (head_estimate v u ih)

theorem cut_row (p : Key Z d × Key Z d) :
    (∑ w, cut Z d p w) ≤ (2:ℝ)^d :=
  split_total d p.1.val p.2.val

theorem cut_bound (x : Key Z d → ℝ) :
    test (cut Z d) x ≤ (4:ℝ)^d * (x ⬝ᵥ x) := by
  convert schur_test cut_nonneg cut_row cut_col_bound (by positivity) x using 2
  rw [← mul_pow]
  norm_num

theorem cut_transpose_bound (x : Key Z d × Key Z d → ℝ) :
    test (cut Z d)ᵀ x ≤ (4:ℝ)^d * (x ⬝ᵥ x) := by
  convert schur_transpose cut_nonneg cut_row cut_col_bound (by positivity) x using 2
  rw [← mul_pow]
  norm_num

end LogRank.Jet
