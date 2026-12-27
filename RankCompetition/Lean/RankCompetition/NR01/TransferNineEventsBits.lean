module

public import RankCompetition.NR01.TransferNineEventsData
public import RankCompetition.NR01.TransferNineCode

/-! A bit survives when the validity flag is set and none\nof the incident labels is missing. The two halves are\nexchanged to compute the events at the other end. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace RankCompetition.NR01.Odd.Nine

theorem firstBits_lt (p x : ℕ) : firstBits p x < 2^192 :=
  lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (by decide))

theorem lastBits_lt (p x : ℕ) : lastBits p x < 2^192 :=
  Nat.mod_lt _ (by decide)

namespace CutOps

variable {p x t a : ℕ}

lemma outside (hx : x < 512) : 512 &&& x ≠ 512 :=
  ne_of_lt (lt_of_le_of_lt Nat.and_le_right hx)

lemma meets (ha : a < 512) :
    a &&& x = a ↔ ∀ j < 9, a.testBit j = true → x.testBit j = true := by
  constructor
  · intro h j _ hj
    have h' := congrArg (fun k : ℕ => k.testBit j) h
    simpa only [Nat.testBit_and,hj,Bool.true_and] using h'
  intro h
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  cases hj : a.testBit j
  · rfl
  have hj' : j < 9 := by
    by_contra! h9
    have hl : a < 2^j := lt_of_lt_of_le (show a < 2^9 from ha) (Nat.pow_le_pow_right (by decide) h9)
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow hl).symm.trans hj)
  simp [h j hj' hj]

lemma unblocked (w x t n : ℕ) :
    (blocked w x n).testBit t = false ↔
    ∀ j < n, (w >>> (192*(j+1))).testBit t = true → x.testBit j = true := by
  induction n with
  | zero => simp [blocked]
  | succ n ih =>
    have hb : (if x.testBit n then 0 else w >>> (192*(n+1))).testBit t = false ↔
        ((w >>> (192*(n+1))).testBit t = true → x.testBit n = true) := by
      cases x.testBit n <;> simp
    rw [blocked,Nat.testBit_or,Bool.or_eq_false_iff,ih,hb]
    constructor
    · intro h j hj
      by_cases he : j = n
      · subst j
        exact h.2
      exact h.1 j (by omega)
    exact fun h => ⟨fun j hj => h j (by omega),h n (by omega)⟩

lemma hit (ht : t < 192) (ha : a < 512) (hv : (word p % 2^192).testBit t = true)
    (hc : ∀ j < 9, (word p >>> (192*(j+1))).testBit t = a.testBit j) :
    (firstBits p x).testBit t = true ↔ a &&& x = a := by
  have neg : ∀ b : Bool, (true ^^ b) = true ↔ b = false := by decide
  change ((word p % 2^192) &&& ((2^192-1) ^^^ blocked (word p) x 9)).testBit t = true ↔ _
  rw [Nat.testBit_and,hv,Bool.true_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
    decide_eq_true ht,neg,unblocked,meets ha]
  exact forall_congr' fun j => forall_congr' fun hj => by rw [hc j hj]

lemma absent (hv : (word p % 2^192).testBit t = false) (hx : x < 512) :
    (firstBits p x).testBit t = true ↔ 512 &&& x = 512 := by
  change ((word p % 2^192) &&& ((2^192-1) ^^^ blocked (word p) x 9)).testBit t = true ↔ _
  rw [Nat.testBit_and,hv,Bool.false_and]
  exact iff_of_false Bool.false_ne_true (outside hx)

lemma swap_bits (p x t : ℕ) (ht : t < 96) :
    (lastBits p x).testBit t = (firstBits p x).testBit (t+96) ∧
    (lastBits p x).testBit (t+96) = (firstBits p x).testBit t := by
  have h1 : t < 192 := by omega
  have h2 : t + 96 < 192 := by omega
  have h3 : (firstBits p x).testBit (96+(t+96)) = false :=
    Nat.testBit_lt_two_pow ((firstBits_lt p x).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  simp only [lastBits,Nat.testBit_mod_two_pow,Nat.testBit_or,Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft,h3]
  simp [h1,h2,show ¬ t ≥ 96 by omega,Nat.add_comm 96 t]

end CutOps

end RankCompetition.NR01.Odd.Nine
