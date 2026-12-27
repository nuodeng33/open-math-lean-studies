module

public import RankCompetition.NR01.GaleClassCheck

/-!
# Checking the field for every pair and triple
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale

namespace Classify

open Bits

theorem allBelow_sound {f : ℕ → Bool} {n i : ℕ} (h : allBelow f n = true)
    (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow,Bool.and_eq_true] at h
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hi
    · exact h.1
    exact ih h.2 hi

theorem collect_iff (f : ℕ → ℕ) (n i : ℕ) :
    (collect f n).testBit i = true ↔ ∃ j < n, (f j).testBit i = true := by
  induction n with
  | zero => simp [collect]
  | succ n ih =>
    rw [collect,Nat.testBit_or,Bool.or_eq_true,ih]
    constructor
    · rintro (ha|⟨j,hj,he⟩)
      · exact ⟨n,by omega,ha⟩
      exact ⟨j,by omega,he⟩
    rintro ⟨j,hj,he⟩
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|hl
    · exact Or.inl he
    exact Or.inr ⟨j,hl,he⟩

theorem bit_iff (i j : ℕ) : (bit i).testBit j = true ↔ i = j := by
  simp [bit,Nat.shiftLeft_eq,Nat.testBit_two_pow,eq_comm]

theorem interval_iff (a b i : ℕ) :
    (interval a b).testBit i = true ↔ a ≤ i ∧ i < b := by
  rw [interval,Nat.testBit_shiftLeft]
  simp only [bit,Nat.shiftLeft_eq,one_mul,
    Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq]
  omega

theorem duo_eq (a b : Label) : unpack (duo a.val b.val) = {a,b} := by
  ext i
  simp only [unpack,mem_filter,mem_univ,true_and,duo,Nat.testBit_or,Bool.or_eq_true,
    bit_iff,mem_insert,mem_singleton,Fin.ext_iff]
  simp [eq_comm]

theorem trio_eq (a b c : Label) : unpack (trio a.val b.val c.val) = {a,b,c} := by
  ext i
  simp only [unpack,mem_filter,mem_univ,true_and,trio,duo,Nat.testBit_or,Bool.or_eq_true,
    bit_iff,mem_insert,mem_singleton,Fin.ext_iff]
  simp [eq_comm,or_assoc]

theorem grid_eq_rep : gridWord = rep 10 120 := by decide +kernel

def verifySlot (a b c : ℕ) :=
  let x := if c == 9 then duo a b else trio a b c
  let i := place x
  decide (i < 120) &&
    (raw i == x) &&
    (get 10 leftWord i == bit a) &&
    (get 10 middleWord i == bit b) &&
    (get 10 rightWord i == if c == 9 then 0 else bit c) &&
    (get 10 lowArc i == interval a b) &&
    (get 10 highArc i == if c == 9 then 0 else interval b c) &&
    (get 10 pairWord i == if c == 9 then 1 else 0)

theorem slot_ok {a b c : ℕ} (ha : a < b) (hb : b < c) (hc : c < 10) :
    verifySlot a b c = true := by
  have h : allBelow (fun k => allBelow (fun j => allBelow (fun i => verifySlot i j k) j) k)
      10 = true := by decide +kernel
  have h₁ := allBelow_sound h hc
  have h₂ := allBelow_sound h₁ hb
  have h₃ := allBelow_sound h₂ ha
  exact h₃

structure Slot (i a b c x : ℕ) : Prop where
  lt : i < 120
  code : raw i = x
  left : get 10 leftWord i = bit a
  middle : get 10 middleWord i = bit b
  right : get 10 rightWord i = if c = 9 then 0 else bit c
  low : get 10 lowArc i = interval a b
  high : get 10 highArc i = if c = 9 then 0 else interval b c
  pair : get 10 pairWord i = if c = 9 then 1 else 0

theorem duo_slot {a b : Label} (h : a < b) :
    Slot (place (duo a b)) a b 9 (duo a b) := by
  have hs := slot_ok (Fin.lt_def.mp h) b.isLt (by decide : 9 < 10)
  simp only [verifySlot,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,↓reduceIte] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩ := hs
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩

theorem trio_slot {a b c : Label} (h : a < b) (h' : b < c) :
    Slot (place (trio a b c)) a b c (trio a b c) := by
  have hs := slot_ok (Fin.lt_def.mp h) (Fin.lt_def.mp h') (c.isLt.trans (by decide))
  simp only [verifySlot,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,c.isLt.ne,↓reduceIte] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩ := hs
  refine ⟨h₁,h₂,h₃,h₄,?_,h₆,?_,?_⟩ <;> simp [c.isLt.ne,h₅,h₇,h₈]


end Classify

end RankCompetition.NR01.Gale
