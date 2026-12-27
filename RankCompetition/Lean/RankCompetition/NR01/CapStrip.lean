module

public import RankCompetition.NR01.CapStripRaw
public import RankCompetition.NR01.CapShape

/-!
Each wide field has room for a full mask of input bits. The staggered multiplier puts the selector bit on the low bit of that field.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

variable {s n j i m a b : ℕ}

theorem below (ha : a < 2^s) (hi : i < s) :
    (2^s * b + a).testBit i = a.testBit i := by
  rw [Nat.two_pow_add_eq_or_of_lt ha, Nat.mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_or,
    Nat.testBit_shiftLeft,decide_eq_false (show ¬s ≤ i by omega)]
  rfl

theorem above (ha : a < 2^s) :
    (2^s * b + a).testBit (i+s) = b.testBit i := by
  rw [Nat.testBit_add,Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos s),
    Nat.div_eq_of_lt ha,Nat.zero_add]

theorem repeat_eq (hs : 0 < s) (n : ℕ) :
    repeatOne s (n+1) = 2^s * repeatOne s n + 1 := by
  rw [repeatOne, Nat.two_pow_add_eq_or_of_lt (Nat.one_lt_two_pow hs.ne'),
    Nat.mul_comm, ← Nat.shiftLeft_eq]

theorem repeats (hm : m < 2^s) (hi : i < s) (n j : ℕ) :
    hit (i+j*s) (m * repeatOne s n) ↔ j < n ∧ hit i m := by
  induction n generalizing j with
  | zero => simp [repeatOne,hit]
  | succ n ih =>
    rw [repeat_eq (by omega),Nat.mul_add,Nat.mul_one,Nat.mul_left_comm]
    cases j with
    | zero =>
      rw [Nat.zero_mul,Nat.add_zero,hit,below hm hi]
      exact (and_iff_right (Nat.zero_lt_succ n)).symm
    | succ j =>
      rw [Nat.succ_mul,← Nat.add_assoc,hit,above hm]
      exact (ih j).trans (and_congr_left' Nat.succ_lt_succ_iff.symm)

theorem repeat_single (hs : 0 < s) (hi : i < s) (n j : ℕ) :
    hit (i+j*s) (repeatOne s n) ↔ j < n ∧ i = 0 := by
  have h := repeats (Nat.one_lt_two_pow hs.ne') hi n j
  rw [Nat.one_mul] at h
  simpa only [hit,Nat.testBit_one_eq_true_iff_self_eq_zero] using h

theorem spread_hit (x : ℕ) (hj : j < 128) :
    hit (j*width) (spread x) ↔ hit j x := by
  rw [spread,hit_both]
  have hg : hit (j*width) (repeatOne width 128) := by
    have h := (repeat_single (by decide : 0 < width) (by decide : 0 < width)
      128 j).mpr ⟨hj,rfl⟩
    simpa only [Nat.zero_add] using h
  have ht : j < width-1 := by unfold width;omega
  have hx := (Nat.mod_lt x (Nat.two_pow_pos 128)).trans_le
    (Nat.pow_le_pow_right (by decide) (by decide : 128 ≤ width-1))
  rw [and_iff_left hg,show j*width = j+j*(width-1) by unfold width;omega,
    repeats hx ht,and_iff_right hj]
  simp only [hit,Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and]

end RankCompetition.NR01.Odd.Ten.Verify
