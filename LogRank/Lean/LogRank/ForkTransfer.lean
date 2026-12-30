module

public import LogRank.ForkPrepare
public import LogRank.ForkPair

/-! A second choice of noise may depend on the other input, but it is never charged to the first projection. -/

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

def shared (p q v : Law G) :=
  Fork.loss (plus p v) (plus q v) - H v

theorem shared_eq (p q v : Law G) (hv : R v v = 0) :
    shared p q v = (H (plus p v) - H v) - (H (plus (plus p q) v) - H (plus q v)) := by
  rw [shared,Fork.loss,commute,← plus_assoc,absorb_same _ _ hv]
  ring

theorem transfer (p q v w : Law G) (hv : R v v = 0) (hw : w ∈ cone v) :
    shared p q v ≤ shared p q w + (Fork.loss (plus p v) w - H v) := by
  have he : H (plus (plus q v) w) = H (plus q w) := absorb _ _ _ hw.2
  have hs := sum_drop p (plus q v) w
  rw [← plus_assoc,he,absorb _ _ _ hw.2] at hs
  rw [shared_eq p q v hv,shared_eq p q w hw.1,Fork.loss,absorb _ _ _ hw.2]
  linarith only [hs]

theorem regular_shared (ht : Binary G) (p q v : Law G) (ha : 1 ≤ a)
    (he : 0 ≤ e) (hp : Regular (plus (plus p q) v) n (H v) a e) :
    shared p q v ≤ rate n * H (plus p q) + e := by
  have hx := Source.walk (n := n) ht (single (plus (plus p q) v)) ha he
    (by rw [single_avg];exact hp)
  rw [single_h] at hx
  have hu := mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add.mpr (entropy_add (plus p q) v)) (rate_pos n).le
  exact (sub_le_sub (pair_le p q v) (le_refl (H v))).trans
    (hx.trans (add_le_add_left hu _))

end LogRank.Fork
