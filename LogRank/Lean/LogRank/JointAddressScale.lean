module

public import LogRank.JointAddressRobust
public import LogRank.ParitySharp

/-! Numerical bounds on translation indices and the density loss per side. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock Angle SlotMove SlotMenu SlotMix PairLaw
variable {D L M T : Type} {s g ℓ : ℕ} {t ε : ℝ}

/-- Each side must retain at least this many inverse powers of two. -/
def loss (n h : ℕ) := n * ParityGrid.side h - 1

theorem loss_succ (hn : 1 ≤ n) (h : ℕ) :
    loss n h + 1 = n * ParityGrid.side h :=
  Nat.sub_add_cancel (Nat.mul_pos hn (ParityGrid.side_pos h))

theorem side_lower (hh : 1 ≤ h) : 4 ≤ ParityGrid.side h :=
  (show 4 ≤ 2*(h+1) by omega).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem side_upper (hh : 1 ≤ h) : ParityGrid.side h ≤ 2^(3*h+1) := by
  rw [ParityGrid.side_eq,pow_succ' _ (3*h)]
  exact Nat.mul_le_mul_left _ (FourTree.width_bounds hh).2

theorem loss_upper (hn : 1 ≤ n) (hh : 1 ≤ h) (hk : h ≤ n) :
    loss n h + 1 ≤ 2^(4*n+1) := by
  rw [loss_succ hn]
  apply (Nat.mul_le_mul Nat.lt_two_pow_self.le (side_upper hh)).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem bits (s d : ℕ) : height (2^s*d+1) ≤ s+d+2 := by
  have he : 2^s*d ≤ 2^(s+d) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
  apply (height_succ _).trans
  have h := height_mono he
  rw [show height (2^(s+d)) = s+d+1 by rw [height,Nat.log_pow (by decide : 1 < 2)]] at h
  omega

theorem room (hn : 8 ≤ n) : 200*n+3 ≤ 2^(2*n) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.mul_succ 2,pow_add]
    norm_num
    omega

end LogRank.JointAddress
