module

public import RankCompetition.NR01.GaleChecks

/-!
The certificate checks every support and both orientations of every cut used by the event table. Unused tests may duplicate a valid cut.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale

def valid (z : Roster) (q : ℕ) :=
  decide (z.size ≤ 32) &&
    (List.range z.size).all (fun j => column q (256+j) == z.entry j) &&
    (List.range 127).all (checkCut z q)

variable {z : Roster} {q i j m k : ℕ}

theorem valid_low (h : valid z q) : z.size ≤ 32 := by
  rw [valid,Bool.and_eq_true,Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1

def joint (z : Roster) (i j : ℕ) := unpack (z.entry i) ∪ unpack (z.entry j)

theorem valid_cut (h : valid z q) (hm : m < 127) :
    Cut z.color (unpack (column q m)) (unpack (column q (128+m))) ∨
    Cut z.color (unpack (column q (128+m))) (unpack (column q m)) := by
  rw [valid,Bool.and_eq_true] at h
  have hv := List.all_eq_true.mp h.2 m (List.mem_range.mpr hm)
  unfold checkCut at hv
  exact check_ok hv

theorem first_tape (hm : m < 127) :
    (tape z q i j).first.testBit m → unpack (column q m) ⊆ joint z i j := by
  unfold joint
  rw [← unpack_join,← reading_iff (by omega : m < 288)]
  simp only [tape,Nat.testBit_mod_two_pow,decide_eq_true hm,Bool.true_and,imp_self]

theorem second_tape (hm : m < 127) :
    (tape z q i j).second.testBit m → unpack (column q (128+m)) ⊆ joint z i j := by
  unfold joint
  rw [← unpack_join,← reading_iff (by omega : 128+m < 288)]
  simp only [tape,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true hm,
    Bool.true_and,imp_self]

theorem last_tape (h : valid z q) (hk : k < z.size) :
    (tape z q i j).contained.testBit k → unpack (z.entry k) ⊆ joint z i j := by
  have h₃ := lt_of_lt_of_le hk (valid_low h)
  rw [valid,Bool.and_eq_true,Bool.and_eq_true] at h
  have he := beq_iff_eq.mp (List.all_eq_true.mp h.1.2 k (List.mem_range.mpr hk))
  unfold joint
  rw [← he,← unpack_join,← reading_iff (by omega : 256+k < 288)]
  simp only [tape,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true h₃,
    Bool.true_and,imp_self]

end RankCompetition.NR01.Gale
