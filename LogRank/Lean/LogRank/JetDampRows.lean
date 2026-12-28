module

public import LogRank.JetDamp
public import LogRank.JetCutRows

/-! The unshuffle row bound depends only on the sum of the two output lengths. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ} [Fintype Z]

private theorem damp_head (u v : List Z)
    (h : ∀ x y : List Z, ∑ w : Key Z d, splitSum w.val (hits x y) ≤
      (2:ℝ)^(x.length+y.length)) :
    (∑ z : Z, ∑ w : Key Z d, splitSum w.val (fun a b => hits u v (z :: a) b)) ≤
      (2:ℝ)^(u.length+v.length)/2 := by
  classical
  cases u with
  | nil =>
    simp only [head_left_nil,sum_const_zero]
    positivity
  | cons x u =>
    rw [sum_comm, List.length_cons, Nat.succ_add, pow_succ, mul_div_cancel_right₀ _ (by norm_num)]
    simp only [head_left_cons,sum_ite_eq',mem_univ,ite_true]
    exact h u v

theorem split_total_lengths (d : ℕ) (u v : List Z) :
    (∑ w : Key Z d, splitSum w.val (hits u v)) ≤ (2:ℝ)^(u.length+v.length) := by
  induction d generalizing u v with
  | zero =>
    rw [key_sum_zero]
    change hits u v [] [] ≤ _
    unfold hits
    split
    · exact one_le_pow₀ (by norm_num)
    exact pow_nonneg (by norm_num) _
  | succ d ih =>
    rw [key_sum_succ]
    change hits u v [] [] +
      (∑ z : Z, ∑ w : Key Z d, splitSum (z :: w.val) (hits u v)) ≤ _
    by_cases h : [] = u ∧ [] = v
    · obtain ⟨rfl,rfl⟩ := h
      have he : hits ([] : List Z) [] [] [] = 1 := ite_eq_left ⟨rfl,rfl⟩
      simp only [splitSum,head_flip,head_left_nil,he,sum_const_zero,add_zero,
        List.length_nil,pow_zero,le_refl]
    rw [show hits u v [] [] = 0 from ite_eq_right h,zero_add]
    simp only [splitSum,head_flip,sum_add_distrib]
    apply (add_le_add (damp_head u v ih) (damp_head v u ih)).trans
    rw [Nat.add_comm v.length u.length,add_halves]

theorem cut_row_lengths (p : Key Z d × Key Z d) :
    (∑ w, cut Z d p w) ≤ (2:ℝ)^(p.1.val.length+p.2.val.length) :=
  split_total_lengths d p.1.val p.2.val

end LogRank.Jet
