module

public import LogRank.LatchErrors

/-! A block of polynomial relative area has rank above seven eighths
when the stability exponent is large compared with the log area cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Latch

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid
variable {X Y Z I : Type} {f : X → Y → Bool} {a b d h k m n r s t u R : ℕ}
variable {A B : Finset Y} {U : Submodule ℝ (Y → ℝ)} {x : X} {g : Y → Bool}

theorem ratio (hr : 0 < r) (hs : 8*s ≤ 7*r) : 2*s^8 < r^8 := by
  apply Nat.lt_of_mul_lt_mul_left (a:=8^8)
  calc
    _ = 2*(8*s)^8 := by rw [mul_pow];ring
    _ ≤ 2*(7*r)^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
    _ = 2*7^8*r^8 := by rw [mul_pow,mul_assoc]
    _ < _ := Nat.mul_lt_mul_of_pos_right (by decide : 2*7^8 < (8:ℕ)^8) (pow_pos hr _)

theorem gap (hr : 2 ≤ r) (hh : r < 2^h) (hk : 0 < k) (hs : 8*s ≤ 7*r) :
    r^k*s^(8*(h*k)) < r^(8*(h*k)) := by
  have ht : 0 < h := Nat.pos_of_ne_zero fun hz => by rw [hz,pow_zero] at hh;omega
  rw [pow_mul s,pow_mul r]
  have hx : r^k ≤ 2^(h*k) := by
    rw [pow_mul];exact Nat.pow_le_pow_left hh.le _
  apply (Nat.mul_le_mul_right _ hx).trans_lt
  rw [← mul_pow]
  exact Nat.pow_lt_pow_left (ratio (by omega) hs) (Nat.mul_pos ht hk).ne'

variable [Fintype X] [Fintype Y]

theorem retains (hc : Stable f d a) (hr : 64 ≤ (bitMatrix f).rank)
    (hr' : (bitMatrix f).rank < 2^h) (hk : 0 < k) (ha : 8*(h*k) ≤ a)
    {S : Finset X} {T : Finset Y}
    (hh : Fintype.card X*Fintype.card Y ≤ (bitMatrix f).rank^k*(S.card*T.card)) :
    7*(bitMatrix f).rank < 8*(bitMatrix (block f S T)).rank := by
  let _ := hc.left
  let _ := hc.right
  by_contra! hs
  have hl : 8*stableRank (block f S T) ≤ 7*(bitMatrix f).rank := by
    unfold stableRank;omega
  have hp := gap (by omega) hr' hk hl
  have he := (hc.weaken ha).rank S T
  rw [show stableRank f = (bitMatrix f).rank from max_eq_right (by omega)] at he
  have ht : 0 < S.card*T.card := Nat.pos_of_mul_pos_left
    ((Nat.mul_pos Fintype.card_pos Fintype.card_pos).trans_le hh)
  have hm := he.trans (Nat.mul_le_mul_right _ hh)
  rw [mul_comm (_^k),mul_assoc (S.card*T.card) (_^k)] at hm
  exact (Nat.mul_lt_mul_of_pos_left hp ht).not_ge hm

end LogRank.Latch
