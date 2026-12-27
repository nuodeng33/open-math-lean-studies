module

public import RankCompetition.NR01.GaleTenReplay
public import RankCompetition.NR01.GaleCarry

/-!
# Soundness of the parallel row test
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Forty.Check

open Gale.Bits

private theorem full_word : repeatAll = rep 22 948 := by decide +kernel

private theorem top_word (b : Bool) : top b = rep 22 (rows b) * 2097152 := by
  cases b <;> decide +kernel

theorem rows_le (b : Bool) : rows b ≤ 948 := by cases b <;> decide

theorem power_and {m d : ℕ} (h : m.testBit d = false) : 2^d &&& m = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i = d
  · subst i
    simp [h]
  simp [Ne.symm hi]

theorem mark_zero {t m j d : ℕ} {b : Bool} (hj : j < rows b)
    (hc : get 22 (col t) j = 2^d) (hm : m < 2^22) (hd : m.testBit d = false) :
    get 22 (markRows t m) j = 0 := by
  rw [markRows,get_and,hc,full_word,get_rep_mul hm (hj.trans_le (rows_le b))]
  exact power_and hd

theorem covered_false {w j : ℕ} {b : Bool} (hj : j < rows b)
    (hz : get 22 w j = 0) (h : covered b w) : False := by
  let u := repeatAll * low
  have hu (i : ℕ) (hi : i < rows b) : get 22 u i = low := by
    unfold u
    rw [full_word,get_rep_mul (show low < 2^22 by decide) (hi.trans_le (rows_le b))]
  have bound (i : ℕ) (hi : i < rows b) :
      get 22 (w &&& u) i + get 22 u i < 2^22 := by
    rw [get_and,hu i hi]
    exact lt_of_le_of_lt (Nat.add_le_add_right Nat.and_le_right _) (by decide)
  have ht : get 22 (top b) j = 2097152 := by
    rw [top_word,get_rep_mul (show 2097152 < 2^22 by decide) hj]
  have he : (((w &&& u) + u) &&& top b) = top b := beq_iff_eq.mp h
  have g := congrArg (fun a => get 22 a j) he
  change get 22 (((w &&& u)+u) &&& top b) j = get 22 (top b) j at g
  rw [get_and,ht,get_sum bound hj,get_and,hz,hu j hj] at g
  exact (by decide : ¬ (((0 &&& low) + low) &&& 2097152) = 2097152) g

theorem get_zeros {α : Type*} {s : List α} {f : α → ℕ} {j : ℕ}
    (h : ∀ i ∈ s, get 22 (f i) j = 0) : get 22 (Verify.anyBit s f) j = 0 := by
  induction s with
  | nil => simp [Verify.anyBit,Gale.Bits.get]
  | cons a s ih =>
    change get 22 (f a ||| Verify.anyBit s f) j = 0
    rw [get_or,h a (by simp),ih (fun i hi => h i (by simp [hi]))]
    rfl

end RankCompetition.NR01.Odd.Ten.Forty.Check
