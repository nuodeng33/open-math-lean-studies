module

public import RankCompetition.NR01.GaleTenCellTest
public import RankCompetition.NR01.CapMembers
public import RankCompetition.NR01.GaleTenAngles

/-!
# Binary codes for active sets and their subsets
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Forty.Check

open Verify Nine
set_option exponentiation.threshold 1100
set_option maxHeartbeats 1000000

def face (x : ℕ) : Face := univ.filter fun i => x.testBit i.val

theorem face_code (X : Face) : face (code X) = X := by
  ext i
  simp [face,test_code]

theorem code_face {x : ℕ} (hx : x < 1024) : code (face x) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 10
  · apply Bool.eq_iff_iff.mpr
    rw [test_code (face x) (⟨i,hi⟩ : Fin 10)]
    simp [face]
  have hh := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 10 ≤ i by omega)
  rw [Nat.testBit_lt_two_pow ((code_lt _).trans_le hh),Nat.testBit_lt_two_pow (hx.trans_le hh)]

theorem hit_or {t a b : ℕ} : hit t (a ||| b) ↔ hit t a ∨ hit t b := by
  simp [hit]

theorem hit_and {t a b : ℕ} : hit t (a &&& b) ↔ hit t a ∧ hit t b := by
  simp [hit]

theorem diff_code (S T : Face) : code (S \ T) = minus (code S) (code T) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 10
  · apply Bool.eq_iff_iff.mpr
    rw [test_code _ (⟨i,hi⟩ : Fin 10),mem_sdiff,
      ← test_code S (⟨i,hi⟩ : Fin 10),← test_code T (⟨i,hi⟩ : Fin 10)]
    simp only [minus,Nat.testBit_xor,Nat.testBit_and]
    cases (code S).testBit i <;> cases (code T).testBit i <;> decide
  have he (X : Face) : (code X).testBit i = false :=
    Nat.testBit_lt_two_pow ((code_lt X).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [minus,he]

theorem union_code (S T : Face) : code (S ∪ T) = code S ||| code T := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 10
  · apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_or,Bool.or_eq_true,test_code _ (⟨i,hi⟩ : Fin 10),
      test_code S (⟨i,hi⟩ : Fin 10),test_code T (⟨i,hi⟩ : Fin 10),mem_union]
  have he (X : Face) : (code X).testBit i = false :=
    Nat.testBit_lt_two_pow ((code_lt X).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [he]

theorem hit_diff {t a b : ℕ} : hit t (minus a b) ↔ hit t a ∧ ¬ hit t b := by
  simp only [minus,hit,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit t <;> cases b.testBit t <;> decide

theorem hit_single {m : ℕ} {X Y : Finset (Fin m)} :
    hit (code X) (1 <<< code Y) ↔ X = Y := by
  simp [hit,Nat.shiftLeft_eq,Nat.testBit_two_pow,code_inj.eq_iff,eq_comm]

set_option maxHeartbeats 4000000 in
private theorem mass_step : (List.range 1024).all (fun x => (List.range 10).all fun i =>
    x.testBit i || mass (2^i ||| x) == mass x + 1) := by decide +kernel

theorem mass_code (S : Face) : mass (code S) = S.card := by
  induction S using Finset.induction_on with
  | empty => rw [code_empty,card_empty]; decide
  | @insert i S hi ih =>
    have h := List.all_eq_true.mp (List.all_eq_true.mp mass_step (code S)
      (List.mem_range.mpr (code_lt S))) i.val (List.mem_range.mpr i.isLt)
    rw [code_insert,card_insert_of_notMem hi,← ih]
    simpa [test_code,hi] using h

private theorem five_bits : (List.range 1024).all (fun i =>
    fives.testBit i == (mass i == 5)) := by decide +kernel

theorem hit_fives (X : Face) : hit (code X) fives ↔ X.card = 5 := by
  have he := List.all_eq_true.mp five_bits (code X) (List.mem_range.mpr (code_lt X))
  unfold hit
  rw [beq_iff_eq.mp he,beq_iff_eq,mass_code]

set_option maxHeartbeats 4000000 in
private theorem columns : (List.range 10).all (fun i => (List.range 1024).all fun k =>
    (withoutBit i).testBit k == !k.testBit i) := by decide +kernel

theorem hit_subsets {m : ℕ} (hm : m ≤ 10) (X Y : Finset (Fin m)) :
    hit (code Y) (subsets (code X)) ↔ Y ⊆ X := by
  have ha : hit (code Y) allLabels := by
    rw [hit,allLabels,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact (code_lt Y).trans_le (Nat.pow_le_pow_right (by decide) hm)
  rw [subsets,hit_all ha]
  have omit_eq (i : ℕ) (hi : i < 10) :
      hit (code Y) (withoutBit i) ↔ ¬ (code Y).testBit i = true := by
    have hh := List.all_eq_true.mp (List.all_eq_true.mp columns i (List.mem_range.mpr hi))
      (code Y) (List.mem_range.mpr ((code_lt Y).trans_le (Nat.pow_le_pow_right (by decide) hm)))
    rw [hit,beq_iff_eq.mp hh]
    simp
  constructor
  · intro h i hi
    have t := h i.val (List.mem_range.mpr (i.isLt.trans_le hm))
    by_contra hn
    rw [ite_eq_right (mt (test_code X i).mp hn),omit_eq _ (i.isLt.trans_le hm),test_code] at t
    exact t hi
  intro h i hi
  split
  · exact ha
  next hn =>
    apply (omit_eq i (List.mem_range.mp hi)).mpr
    intro ht
    have hj : i < m := by
      by_contra h'
      have hz := Nat.testBit_lt_two_pow ((code_lt Y).trans_le
        (Nat.pow_le_pow_right (by decide) (le_of_not_gt h')))
      simp [ht] at hz
    exact hn ((test_code X ⟨i,hj⟩).mpr (h ((test_code Y ⟨i,hj⟩).mp ht)))

end RankCompetition.NR01.Odd.Ten.Forty.Check
