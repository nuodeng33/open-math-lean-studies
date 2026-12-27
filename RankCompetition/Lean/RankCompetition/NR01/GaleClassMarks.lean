module

public import RankCompetition.NR01.GaleClassSlots

/-!
# One marker per occupied field
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale

namespace Classify

open Bits

variable {m d i j y : ℕ}

theorem bit_and (m j : ℕ) : (m &&& bit j) ≠ 0 ↔ m.testBit j = true := by
  constructor
  · intro h
    by_contra hm
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Bool.eq_iff_iff,Nat.testBit_and,Bool.and_eq_true,bit_iff]
    simp
    intro hi he
    exact hm (he.symm ▸ hi)
  intro hj he
  have h : (m &&& bit j).testBit j = true := by
    rw [Nat.testBit_and,Bool.and_eq_true,bit_iff]
    exact ⟨hj,rfl⟩
  simp [he] at h

theorem bit9 {x : ℕ} (h : x < 1024) :
    x.testBit 9 = true ↔ 512 ≤ x := by
  have hh : x/2^9 < 2 := by omega
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,Nat.mod_eq_of_lt hh]
  omega

theorem marked (hm : m < 256) (hi : i < 120) (y : ℕ) :
    (mark m y).testBit (10*i) = true ↔ (m &&& get 10 y i) ≠ 0 := by
  have hs (j : ℕ) (hj : j < 120) : get 10 (rep 10 120 * m &&& y) j +
      get 10 (rep 10 120 * 511) j < 2^10 := by
    rw [get_and,get_rep_mul (by omega : m < 2^10) hj,get_rep_mul (by decide : 511 < 2^10) hj]
    have hle : m &&& get 10 y j ≤ m := Nat.and_le_left
    omega
  rw [mark,grid_eq_rep,Nat.testBit_shiftRight,add_comm 9,← get_bit (by decide : 9 < 10),
    bit9 (get_lt _ _ _),get_sum hs hi,get_and,get_rep_mul (by omega : m < 2^10) hi,
    get_rep_mul (by decide : 511 < 2^10) hi]
  omega

theorem mark_bit (hm : m < 256) (hi : i < 120) (h : get 10 y i = bit j) :
    (mark m y).testBit (10*i) = m.testBit j := by
  rw [Bool.eq_iff_iff,marked hm hi,h,bit_and]

theorem grid_field (hi : i < 120) : get 10 gridWord i = 1 := by
  rw [grid_eq_rep]
  simpa only [mul_one] using get_rep_mul (show 1 < 2^10 by decide) hi

theorem grid_bit (hi : i < 120) : gridWord.testBit (10*i) = true := by
  rw [← Nat.add_zero (10*i),← get_bit (by decide : 0 < 10),grid_field hi]
  decide

theorem pairs_bit (h : get 10 pairWord i = j) :
    pairWord.testBit (10*i) = j.testBit 0 := by
  rw [← Nat.add_zero (10*i),← get_bit (by decide : 0 < 10),h]

theorem xor_true {a b : Bool} : Bool.xor a b = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

theorem pair_hit {a b : Label} (hm : m < 256) (hd : d < 256)
    (hab : a < b) (h₁ : m.testBit a.val ≠ m.testBit b.val)
    (h₂ : d &&& interval a b = 0) :
    (choices m d).testBit (10*place (duo a b)) = true := by
  have hs := duo_slot hab
  have hp : pairWord.testBit (10*place (duo a b)) = true := pairs_bit hs.pair
  have hz : (mark d lowArc).testBit (10*place (duo a b)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact (marked hd hs.lt lowArc).mp h (by rw [hs.low];exact h₂)
  simp only [choices,colors,ties,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,
    mark_bit hm hs.lt hs.left,mark_bit hm hs.lt hs.middle,grid_bit hs.lt,hp,hz,
    Bool.and_eq_true,Bool.or_eq_true,xor_true]
  exact ⟨⟨trivial,h₁,Or.inr trivial⟩,Or.inl ⟨trivial,by decide⟩⟩

theorem triple_hit {a b c : Label} (hm : m < 256) (hd : d < 256)
    (hab : a < b) (hbc : b < c)
    (h₁ : m.testBit a.val ≠ m.testBit b.val) (h₂ : m.testBit b.val ≠ m.testBit c.val)
    (h₃ : d &&& interval a b ≠ 0) (h₄ : d &&& interval b c ≠ 0) :
    (choices m d).testBit (10*place (trio a b c)) = true := by
  have hs := trio_slot hab hbc
  have hi : get 10 rightWord (place (trio a b c)) = bit c := by rw [hs.right];simp [c.isLt.ne]
  have hx : get 10 highArc (place (trio a b c)) = interval b c := by rw [hs.high];simp [c.isLt.ne]
  have h₅ := (marked hd hs.lt lowArc).mpr (hs.low.symm ▸ h₃)
  have h₆ := (marked hd hs.lt highArc).mpr (hx.symm ▸ h₄)
  simp only [choices,colors,ties,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,
    mark_bit hm hs.lt hs.left,mark_bit hm hs.lt hs.middle,mark_bit hm hs.lt hi,
    grid_bit hs.lt,h₅,h₆,Bool.and_eq_true,Bool.or_eq_true,xor_true]
  exact ⟨⟨trivial,h₁,Or.inl h₂⟩,Or.inr ⟨trivial,trivial⟩⟩


end Classify

end RankCompetition.NR01.Gale
