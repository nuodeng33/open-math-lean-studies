module

public import LogRank.VolumeLargeMinor

/-! From bounded determinants to low deterministic communication. The density assumption can be imposed locally. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Volume

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real

variable [Fintype X] [Fintype Y] {f : X → Y → Bool} {B L : ℝ}

theorem two_height (hb : 1 ≤ B) (r : ℕ) : 1 ≤ 2*(8*B*height (r+1)) := by
  have hz : (1:ℝ) ≤ height (r+1) := by exact_mod_cast height_pos (r+1)
  have ht := le_mul_of_one_le_right (show 0 ≤ B by linarith) hz
  linarith

theorem Minors.protocol (h : Minors (Paths.signed f) B)
    (hr : (commMatrix f).rank ≤ r) (hb : 1 ≤ B) :
    detCommComplexity f ≤ cost r 0 (8*B*height (r+1)) :=
  bound (min_access h (zero_le_one.trans hb)
    ((Paths.signed_rank f).trans (Nat.add_le_add_right hr 1))) (two_height hb r) hr

theorem local_improved (h : Access f q L) (hr : (commMatrix f).rank ≤ r) (hl : 1 ≤ 2*L)
    (hc : let J := 1+log ((r:ℝ)+1)
          let G := 1+log (2*L)
          G*(1+log J) ≤ J) :
    let J := 1+log ((r:ℝ)+1)
    detCommComplexity f ≤ height r*(q+1+⌊exp (6800034000*√J)⌋₊+1+height r)+3 := by
  intro J
  let G := 1+log (2*L)
  change G*(1+log J) ≤ J at hc
  have hj : 1 ≤ J := le_add_of_nonneg_right (log_nonneg (by simp))
  have hg : 1 ≤ G := le_add_of_nonneg_right (log_nonneg hl)
  have hp : 0 < G := zero_lt_one.trans_le hg
  have he : G ≤ J := (le_mul_of_one_le_right hp.le (le_add_of_nonneg_right (log_nonneg hj))).trans hc
  have hx : √(G*(1+log G)) ≤ √J :=
    sqrt_le_sqrt ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (log_le_log hp he)) hp.le).trans hc)
  have hu : charge r L ≤ exp (6800034000*√J) := by
    apply exp_le_exp_of_le
    change 3400017000 * (√J+√(G*(1+log G))) ≤ _
    linarith only [hx]
  exact (bound h hl hr).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left (Nat.floor_mono hu) _) _) _)) _)

end LogRank.Volume
