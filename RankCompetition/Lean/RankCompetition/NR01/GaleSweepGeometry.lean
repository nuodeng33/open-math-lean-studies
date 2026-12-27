module

public import RankCompetition.NR01.GaleSweepRoute
public import RankCompetition.NR01.TransferNineMoves
public import RankCompetition.NR01.TransferNineEvents

/-! The board uses the checked supports, the ordered neighbor
lists and both orientations of the signed tests. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Sweep

open RankCompetition.NR01.Odd RankCompetition.NR01.Gale.Flag

def board (p : Fin 276) : Board where
  size := (Nine.row p).length
  tile := Nine.tile p.val
  move := Nine.moves p.val
  first := Nine.firstBits p.val
  last := Nine.lastBits p.val
  limit := by
    change (Nine.roster[p.val]?.getD []).length ≤ 30
    rw [Nine.row_size _ p.isLt,Nine.maskCount]
    split_ifs <;> decide
  xbound := fun _ _ => Nat.mod_lt _ (by decide)
  fbound := Nine.firstBits_lt p.val
  lbound := Nine.lastBits_lt p.val

namespace Geometry

lemma contains_bit {m x j : ℕ} (h : m &&& x = m) (hj : m.testBit j = true) :
    x.testBit j = true := by
  have e := congrArg (fun a : ℕ => a.testBit j) h
  simpa only [Nat.testBit_and,hj,Bool.true_and] using e

lemma extend {m x : ℕ} (h : m &&& x = m) (y : ℕ) : m &&& (x ||| y) = m := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,Nat.testBit_or]
  cases hj : m.testBit j
  · rfl
  simp [contains_bit h hj]

lemma carry (p : Fin 276) (i j r : ℕ)
    (h : ((board p).last ((board p).tile i)).testBit r) :
    ((board p).last (united (board p) i j)).testBit r := by
  obtain ⟨_,_,_,he⟩ := Nine.event_bits p r
  have ht : Nine.tile p.val i < 512 := Nat.mod_lt _ (by decide)
  exact ((he _ (Nine.MoveOps.union_lt p.val i j)).2).mpr (extend (((he _ ht).2).mp h) _)

def slot (L : ℕ) [NeZero L] (i : ℕ) : Fin L := Fin.ofNat L i

variable {L : ℕ} [NeZero L]

lemma slot_val (i : ℕ) : (slot L i).val = i%L := by rfl

lemma slot_of_fin (i : Fin L) : slot L i.val = i := by
  apply Fin.ext
  rw [slot_val,Nat.mod_eq_of_lt i.isLt]

lemma slot_mod (i : ℕ) : slot L (i%L) = slot L i := by
  apply Fin.ext
  rw [slot_val,slot_val,Nat.mod_mod]

lemma slot_zero : slot L 0 = 0 := by
  apply Fin.ext
  rw [slot_val,Nat.zero_mod,Fin.val_zero]

lemma slot_self : slot L L = 0 := by
  apply Fin.ext
  rw [slot_val,Nat.mod_self,Fin.val_zero]

lemma slot_add (i j : ℕ) : slot L (i+j) = slot L i + slot L j := by
  apply Fin.ext
  rw [Fin.val_add,slot_val,slot_val,slot_val,← Nat.add_mod]

lemma slot_succ (i : ℕ) : slot L (i+1) = slot L i + 1 := by
  rw [slot_add]
  rfl

lemma slot_sub {i j : ℕ} (h : j ≤ i) : slot L (i-j) = slot L i - slot L j := by
  rw [eq_sub_iff_add_eq,← slot_add,Nat.sub_add_cancel h]

lemma slot_lt {i j : ℕ} (h : i < j) (hj : j < L) : slot L i < slot L j := by
  change (slot L i).val < (slot L j).val
  rw [slot_val,slot_val,Nat.mod_eq_of_lt (h.trans hj),Nat.mod_eq_of_lt hj]
  exact h

end Geometry

end RankCompetition.NR01.Gale.Sweep
