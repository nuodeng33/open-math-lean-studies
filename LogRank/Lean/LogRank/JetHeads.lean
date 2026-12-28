module

public import LogRank.JetKeySum

/-! For a fixed pair of outputs, the next letter has at most two possible sources. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

theorem head_left_nil (z : Z) (w v : List Z) :
    splitSum w (fun a b => hits [] v (z :: a) b) = 0 := by
  rw [split_congr _ _ (fun _ _ => 0) (fun a b _ => by simp [hits]),split_const,mul_zero]

open scoped Classical in
theorem head_left_cons (z x : Z) (w u v : List Z) :
    splitSum w (fun a b => hits (x :: u) v (z :: a) b) =
      if z = x then splitSum w (hits u v) else 0 := by
  classical
  by_cases he : z = x
  · rw [ite_eq_left he,he]
    apply split_congr
    intro a b _
    simp only [hits,List.cons.injEq,true_and]
  rw [ite_eq_right he,split_congr _ _ (fun _ _ => 0)
    (fun a b _ => by simp [hits,he]),split_const,mul_zero]

theorem head_flip (z : Z) (w u v : List Z) :
    splitSum w (fun a b => hits u v a (z :: b)) =
    splitSum w (fun a b => hits v u (z :: a) b) := by
  rw [← split_swap w (fun a b => hits v u (z :: a) b)]
  apply split_congr
  intro a b _
  unfold hits
  split_ifs <;> grind

variable [Fintype Z]

theorem head_estimate (u v : List Z)
    (h : ∀ x y : List Z, ∑ w : Key Z d, splitSum w.val (hits x y) ≤ (2:ℝ)^d) :
    (∑ z : Z, ∑ w : Key Z d, splitSum w.val (fun a b => hits u v (z :: a) b)) ≤ (2:ℝ)^d := by
  classical
  cases u with
  | nil => simp [head_left_nil]
  | cons x u =>
    rw [sum_comm]
    simpa only [head_left_cons,sum_ite_eq',mem_univ,ite_true] using h u v

end LogRank.Jet
