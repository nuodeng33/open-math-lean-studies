module

public import RankCompetition.NR01.TransferTenZip
public import RankCompetition.NR01.TransferTenFastCore

/-! Boolean and arithmetic operations on field indicators can
be checked at a single occupied position. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset RankCompetition.NR01.Gale.Bits
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Fast

variable {a b i j n k p : ℕ} {x : Layer} {s : List ℕ} {f : ℕ → ℕ}

lemma on_or : onBit (a ||| b) i ↔ onBit a i ∨ onBit b i := by simp [onBit]
lemma on_and : onBit (a &&& b) i ↔ onBit a i ∧ onBit b i := by simp [onBit]

lemma on_neg (hi : i < x.size) : onBit (neg x a) i ↔ ¬ onBit a i := by
  have hh : (full x).testBit (32*i) = true := bank_iff.mpr hi
  simp [onBit,neg,Nat.testBit_xor,hh]

lemma on_plane (hi : i < x.size) (hj : j < 32) :
    onBit (plane x j) i ↔ (get 32 x.word i).testBit j = true := by
  rw [plane,on_and,get_bit hj]
  have hh : onBit (full x) i := bank_iff.mpr hi
  rw [and_iff_left hh,onBit,Nat.testBit_shiftRight,Nat.add_comm]

lemma on_some : onBit (someIn s f) i ↔ ∃ k ∈ s, onBit (f k) i := by
  induction s with
  | nil => simp [someIn,onBit]
  | cons a s ih =>
    change onBit (f a ||| someIn s f) i ↔ _
    rw [on_or,ih]
    simp

lemma on_every (hi : i < x.size) :
    onBit (every x s f) i ↔ ∀ k ∈ s, onBit (f k) i := by
  induction s with
  | nil =>
    have hh : onBit (full x) i := bank_iff.mpr hi
    simp [every,hh]
  | cons a s ih =>
    change onBit (f a &&& every x s f) i ↔ _
    rw [on_and,ih]
    simp

lemma sparse_some (s : List ℕ) (h : ∀ k ∈ s, Sparse (f k)) : Sparse (someIn s f) := by
  induction s with
  | nil =>
    intro i
    exact (get_eq_zero (t:=0) (show someIn [] f < 2^(32*0) by simp [someIn]) (Nat.zero_le i)).le.trans
      (Nat.zero_le _)
  | cons a s ih =>
    exact (h _ (List.mem_cons_self ..)).or (ih fun k hk => h _ (List.mem_cons_of_mem _ hk))

lemma sparse_plane (x : Layer) (j : ℕ) : Sparse (plane x j) := (sparse_bank x.size).and_right _

lemma sparse_seen (p d : ℕ) (x : Layer) : Sparse (seen p x d) :=
  sparse_some _ fun k _ => sparse_plane x k

lemma get_plus (h : ∀ k ∈ s, Sparse (f k)) (hs : s.length < 2^32) (i : ℕ) :
    get 32 (plus s f) i = (s.filter (fun k => (f k).testBit (32*i))).length := by
  induction s generalizing i with
  | nil =>
    exact get_eq_zero (t:=0) (by simp [plus]) (Nat.zero_le _)
  | cons a s ih =>
    have ha := h a (List.mem_cons_self ..)
    have h' := ih (fun k hk => h _ (List.mem_cons_of_mem _ hk)) (by simp at hs;omega)
    have hh (j) : get 32 (f a) j + get 32 (plus s f) j < 2^32 := by
      rw [h']
      have h₀ := ha j
      have h₁ := List.length_filter_le (fun k => (f k).testBit (32*j)) s
      simp only [List.length_cons] at hs
      omega
    change get 32 (f a + plus s f) i = _
    rw [get_sum (t:=i+1) (fun j _ => hh j) (by omega),h',List.filter_cons]
    split
    next he =>
      rw [(sparse_iff ha).mp he,List.length_cons,Nat.add_comm]
    next he =>
      have hva : get 32 (f a) i ≠ 1 := mt (sparse_iff ha).mpr he
      rw [show get 32 (f a) i = 0 by have := ha i;omega,zero_add]

lemma get_constant (hi : i < x.size) (hk : k < 2^32) : get 32 (k * full x) i = k := by
  rw [full,bank_eq,mul_comm]
  exact get_rep_mul hk hi
end RankCompetition.NR01.Odd.Ten.Fast
