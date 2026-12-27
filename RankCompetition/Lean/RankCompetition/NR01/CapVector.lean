module

public import RankCompetition.NR01.TransferNineCode

/-!
Many 30-bit choices are tested simultaneously. Place one column from each 32-bit field on a separate rail. The interpretation lemma covers every word, including the last one in a short input block.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

/-- One bit in each of the first m words. -/
def rail : ℕ → ℕ
  | 0 => 0
  | m+1 => (rail m <<< 32) ||| 1

theorem rail_test (m i : ℕ) :
    (rail m).testBit i = true ↔ i % 32 = 0 ∧ i / 32 < m := by
  induction m generalizing i with
  | zero => simp [rail]
  | succ m ih =>
    rw [rail,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,ih,Nat.testBit_one_eq_true_iff_self_eq_zero]
    omega

abbrev Chunk := ℕ × ℕ

def words (b : Chunk) :=
  (List.range b.1).map fun i => (b.2 >>> (32*i)) % 2^32

def lanes (f : Chunk → ℕ) : List Chunk → ℕ
  | [] => 0
  | b :: bs => (f b &&& rail b.1) ||| (lanes f bs <<< 1)

def full (bs : List Chunk) := lanes (fun b => rail b.1) bs

def plane (bs : List Chunk) (i : ℕ) := lanes (fun b => b.2 >>> i) bs

theorem lanes_clear (f : Chunk → ℕ) (bs : List Chunk) (i : ℕ)
    (h : bs.length ≤ i % 32) : (lanes f bs).testBit i = false := by
  induction bs generalizing i with
  | nil => simp [lanes]
  | cons b bs ih =>
    rw [List.length_cons] at h
    rw [lanes,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
      ih (i-1) (by omega),Bool.eq_false_iff.mpr (mt (rail_test b.1 i).mp (by omega))]
    simp

theorem lanes_head (f : Chunk → ℕ) (b : Chunk) (bs : List Chunk) (i : ℕ)
    (hl : bs.length < 32) (hi : i < b.1) :
    (lanes f (b::bs)).testBit (32*i) = (f b).testBit (32*i) := by
  rw [lanes,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
    (rail_test _ _).mpr (by omega)]
  by_cases he : i = 0
  · simp [he]
  rw [lanes_clear f bs _ (by omega)]
  simp

theorem lanes_next (f : Chunk → ℕ) (b : Chunk) (bs : List Chunk) (i : ℕ)
    (hi : i % 32 < bs.length) (hl : bs.length < 32) :
    (lanes f (b::bs)).testBit (i+1) = (lanes f bs).testBit i := by
  rw [lanes,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
    Bool.eq_false_iff.mpr (mt (rail_test b.1 (i+1)).mp (by omega))]
  simp

structure BitRow (bs : List Chunk) (w t : ℕ) : Prop where
  active : (full bs).testBit t
  digits : ∀ i < 30, (plane bs i).testBit t = w.testBit i

theorem bitrow_of_mem {w : ℕ} {bs : List Chunk} (hb : bs.length ≤ 32)
    (hw : w ∈ bs.flatMap words) : ∃ t, t % 32 < bs.length ∧ BitRow bs w t := by
  induction bs with
  | nil => simp at hw
  | cons b bs ih =>
    rw [List.length_cons] at hb
    rw [List.flatMap_cons,List.mem_append] at hw
    rcases hw with hw | hw
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
      have hh := List.mem_range.mp hi
      refine ⟨32*i,by rw [List.length_cons]; omega,?_,?_⟩
      · unfold full
        rw [lanes_head _ _ _ _ (by omega) hh]
        exact (rail_test _ _).mpr (by omega)
      intro k hk
      unfold plane
      rw [lanes_head _ _ _ _ (by omega) hh,Nat.testBit_shiftRight,Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight, Nat.add_comm k,decide_eq_true (show k < 32 by omega),
        Bool.true_and]
    obtain ⟨t,ht,hd⟩ := ih (by omega) hw
    refine ⟨t+1,by rw [List.length_cons];omega,?_,?_⟩
    · unfold full
      rw [lanes_next _ _ _ _ ht (by omega)]
      exact hd.active
    intro k hk
    unfold plane
    rw [lanes_next _ _ _ _ ht (by omega)]
    exact hd.digits k hk

end RankCompetition.NR01.Odd.Ten.Verify
