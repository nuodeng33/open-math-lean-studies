module

public import LogRank.ForkBase

/-! Marginals and cost of a conditional sum and its first summand. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fork

open Finset Real
open scoped Classical
open LogRank.Spread
variable {A B C D I J G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [Fintype G] [AddCommGroup G]
variable {u b t a e l m : ℝ} {n k : ℕ}

namespace Source

theorem d_eq (X : Source G I) :
    X.d = E X.law (fun i => E X.law (fun j => Fork.loss (X.val i) (X.val j))) := by
  simp only [d,h,up,E_pair,Fork.loss,E_sub,E_add,E_const]
  ring

theorem h_down (X : Source G I) : X.down.h = X.d := by
  rw [d_eq]
  simp only [h,down,E_draw,edge_entropy,E_pair,Fork.loss]

theorem h_up (X : Source G I) : X.up.h = 2 * X.h - X.d := by rw [d]; ring

omit [AddCommGroup G] in
theorem h_le (X : Source G I) : X.h ≤ H X.avg := mix_ge _ _

theorem d_le (X : Source G I) : X.d ≤ X.h := by
  rw [d_eq,h]
  refine E_le fun i _ => ?_
  rw [← E_const X.law (H (X.val i))]
  exact E_le fun j _ => by unfold Fork.loss; linarith only [H_plus_right (X.val i) (X.val j)]

theorem avg_up (X : Source G I) : X.up.avg = plus X.avg X.avg := by
  apply law_ext
  intro f
  simp only [avg,up,E_mix,E_pair,E_plus]
  apply E_eq
  intro i _
  rw [E_swap]

theorem avg_down (X : Source G I) : X.down.avg = X.avg := by
  apply law_ext
  intro f
  simp only [avg,down,E_mix,E_draw,E_pair]
  apply E_eq
  intro i _
  rw [← E_const X.law (E (X.val i) f)]
  apply E_eq
  intro j _
  rw [← E_mix,edge_mix]

end Source

end LogRank.Fork
