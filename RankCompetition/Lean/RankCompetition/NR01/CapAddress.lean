module

public import RankCompetition.NR01.CapVector
public import RankCompetition.NR01.TransferTenMasks

/-!
Boolean operations on sets of candidate cuts and integer names for individual cells. One rail is interpreted at a time.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

open Nine

variable {α : Type} {m p t : ℕ} {bs : List Chunk}

def hit (t a : ℕ) : Prop := a.testBit t = true

theorem hit_any {s : List α} {f : α → ℕ} :
    hit t (anyBit s f) ↔ ∃ i ∈ s, hit t (f i) := by
  induction s with
  | nil => simp [anyBit,hit]
  | cons b s ih =>
    change hit _ (f b ||| anyBit s f) ↔ _
    simp only [hit,Nat.testBit_or,Bool.or_eq_true] at *
    rw [ih]
    simp

theorem hit_all {s : List α} {f : α → ℕ} {u : ℕ} (hu : hit t u) :
    hit t (allBit s f u) ↔ ∀ i ∈ s, hit t (f i) := by
  induction s with
  | nil => simp [allBit,hu]
  | cons b s ih =>
    change hit _ (f b &&& allBit s f u) ↔ _
    simp only [hit,Nat.testBit_and,Bool.and_eq_true] at *
    rw [ih]
    simp

theorem hit_minus {u a : ℕ} (h : hit t u) : hit t (minus u a) ↔ ¬ hit t a := by
  unfold hit at *
  simp [minus,Nat.testBit_xor,Nat.testBit_and,h]

theorem code_and (S T : Finset (Fin m)) : code (S ∩ T) = code S &&& code T := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m
  · let j : Fin m := ⟨i,hi⟩
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_and,Bool.and_eq_true,test_code _ j,test_code _ j,test_code _ j,mem_inter]
  have h (A : Finset (Fin m)) : (code A).testBit i = false :=
    Nat.testBit_lt_two_pow ((code_lt A).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [Nat.testBit_and,h,h,h]
  rfl

theorem code_subset {S T : Finset (Fin m)} :
    code S &&& code T = code S ↔ S ⊆ T := by
  rw [← code_and,code_inj.eq_iff,inter_eq_left]

theorem core_eq (p : ℕ) (i : Fin 30) : core p i.val = code (maskCell p i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 9
  · apply Bool.eq_iff_iff.mpr
    have hu : hit j (2^9-1) := by rw [hit,Nat.testBit_two_pow_sub_one,decide_eq_true hj]
    change hit j (minus _ _) ↔ _
    rw [hit_minus hu,test_code _ (⟨j,hj⟩ : Fin 9)]
    simp [maskCell,hit]
  have he := Nat.testBit_lt_two_pow ((code_lt (maskCell p i)).trans_le
    (Nat.pow_le_pow_right (by decide) (show 9 ≤ j by omega)))
  rw [core,minus,Nat.testBit_xor,Nat.testBit_and,he,Nat.testBit_two_pow_sub_one,decide_eq_false hj]
  rfl

theorem code_cast (Y : Finset (Fin 9)) : code (Y.image Fin.castSucc) = code Y := by
  rw [Nine.code,Nine.code,image_image]
  rfl

end RankCompetition.NR01.Odd.Ten.Verify
