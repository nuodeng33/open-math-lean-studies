module

public import LogRank.ForkGap
public import LogRank.ForkRate

/-! A linear induction on the two descendants. Only the marginal laws must be regular. -/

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

theorem low (ht : Binary G) (X : Source G I) (ha : 1 ≤ a)
    (h : Regular X.avg (n+1) b a e) :
    X.down.d - b ≤ e + 1542*X.gap := by
  have hi := h 1 (by omega)
  have hx : X.down.up.avg = doubled X.avg 1 := by rw [avg_up,avg_down];rfl
  rw [← hx] at hi
  have h₀ := inverse_bound_sharp ht X.down.up b a ha hi.2
  have hb := X.down.up.h_le
  have hr := mul_le_mul_of_nonneg_left (bsg_cost ht X) (by linarith only [ha] : 0 ≤ 257*a)
  apply (sub_le_sub X.down.d_up (le_refl b)).trans
  apply le_of_mul_le_mul_left _ (by linarith only [ha] : 0 < a)
  linarith only [hr,h₀,hb,hi.1]

theorem walk (ht : Binary G) (X : Source G I) (ha : 1 ≤ a) (he : 0 ≤ e)
    (h : Regular X.avg n b a e) :
    X.d - b ≤ rate n * (X.h-b) + e := by
  induction n generalizing I with
  | zero =>
    rw [rate,Nat.cast_zero,add_zero,div_self (by norm_num),one_mul]
    linarith only [X.d_le,he]
  | succ n ih =>
    have hl := ih X.up (by rw [avg_up];exact h.left)
    have hr := ih X.down (by rw [avg_down];exact h.right)
    rw [h_up] at hl
    rw [h_down] at hr
    exact propagate (split ht X) (low ht X ha h) he hl hr

end Source

end LogRank.Fork
