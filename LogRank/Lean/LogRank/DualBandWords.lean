module

public import LogRank.DualBandProbe

/-! A common difficult word with unequal penalties, or with one additional vanishing condition. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.DualBand

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure RealMenu StructureCompetition
variable {s j a z N l p : ℕ} {f : X → Y → Bool}

variable [Fintype X] {x y : X → ℝ}

omit [Fintype X] in
theorem transpose_word (x y : X → ℝ) (a b c d : Bool) :
    word x y a b c d = word y x a c b d := by
  funext i
  simp only [word]
  cases yes (x i) <;> cases yes (y i) <;> rfl

theorem pair (hy : ∑ i, |y i| = 4)
    (hx : (∑ i, |x i| = 6) ∨ (∑ i, |x i| = 4) ∧ ∑ i, x i * spin y i = 0) :
    ∃ w : X → Bool, 1 ≤ |val w x| ∧ 1 ≤ |val w y| := by
  by_contra! hn
  have hn' (w : X → Bool) : Avoid (val w x) (val w y) := by
    rcases lt_or_ge |val w x| 1 with h|h
    · exact Or.inl (abs_lt.mp h)
    exact Or.inr (abs_lt.mp (hn w h))
  have hz (a b c d : Bool) := hn' (word x y a b c d)
  simp only [test x y] at hz
  simp only [transpose_word x y,test y x] at hz
  have ht := (split y x y).trans hy
  rw [add_right_comm (amt y x y true true)] at ht
  rcases hx with h|⟨h,hu⟩
  · refine mixed (pos ..) (pos ..) (pos ..) (pos ..) (pos ..) (pos ..) (pos ..) (pos ..)
      ((split x y x).trans h) ht
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simpa [takeIf,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hz true false false false
    · simpa [takeIf,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hz false true false false
    · simpa [takeIf,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hz false false true false
    · simpa [takeIf,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hz false false false true
    · simpa [takeIf,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hz true false true false
    · simpa [takeIf,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hz false true false true
    · simpa [takeIf,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hz true true true false
    · simpa [takeIf,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hz true true false true
    · simpa [takeIf,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hz true false true true
    · simpa [takeIf,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hz false true true true
  · refine quarter ((split x y x).trans h) ht
      ((aligned x y).trans hu) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simpa [takeIf,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hz true false false false
    · simpa [takeIf,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hz false true false false
    · simpa [takeIf,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hz false false true false
    · simpa [takeIf,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hz false false false true
    · simpa [takeIf,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hz true true true false
    · simpa [takeIf,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hz true true false true
    · simpa [takeIf,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hz true false true true
    · simpa [takeIf,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hz false true true true

end LogRank.DualBand
