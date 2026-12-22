module

public import ShiftProfiles.Assign

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

namespace Slots

variable {s c : ℕ → ℕ} {a t i j y z l x k J : ℕ} {d : ℝ}

lemma gap (mono : Antitone (load s a t)) (le : x ≤ y) (z : ℕ) :
    count s a t (x+z) + count s a t y ≤ count s a t x + count s a t (y+z) := by
  induction z with
  | zero => simp
  | succ z ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc]
    have one := step s a t (x+z)
    have two := step s a t (y+z)
    have := mono (Nat.add_le_add_right le z)
    omega

lemma convex (mono : Antitone (load s a t)) (sum : x+y ≤ 2*k) :
    2 * count s a t k ≤ count s a t x + count s a t y := by
  wlog small : x ≤ y generalizing x y
  · rw [Nat.add_comm]
    exact this (by omega) (by omega)
  by_cases le : y ≤ k
  · have one := anti s a t le
    have two := anti s a t small
    omega
  have main := gap mono (show x ≤ k by omega) (k-x)
  have one := anti s a t (show y ≤ k+(k-x) by omega)
  rw [Nat.add_sub_of_le (show x ≤ k by omega)] at main
  omega

def Capped (s : ℕ → ℕ) (a t J : ℕ) := ∀ i, a ≤ i → i < t → s i < J

lemma Capped.before (cap : Capped s a t J) (hi : i ≤ t) : Capped s a i J :=
  fun j hj lt => cap j hj (lt.trans_le hi)

lemma Capped.empty (cap : Capped s a t J) : count s a t J = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨it,ai,ge⟩ := mem.mp hi
  exact ge.not_gt (cap i ai it)

lemma Capped.last (cap : Capped s a t J) (small : x < count s a t 0) :
    ∃ y, y < J ∧ x < count s a t y ∧ count s a t (y+1) ≤ x := by
  classical
  have ex : ∃ y, count s a t y ≤ x := ⟨J,by rw [cap.empty];omega⟩
  have le : Nat.find ex ≤ J := Nat.find_min' ex (by rw [cap.empty];omega)
  have found := Nat.find_spec ex
  have pos : 0 < Nat.find ex := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad] at found
    omega
  exact ⟨Nat.find ex-1,by omega,lt_of_not_ge (Nat.find_min ex (by omega)),by
    rw [Nat.sub_add_cancel pos]
    exact found⟩

lemma pair (cap : Capped s a t J) (mono : Antitone (load s a t))
    (small : x < count s a t 0) (small' : y < count s a t 0)
    (total : x+y < 2*count s a t k) :
    ∃ u v, u < J ∧ v < J ∧ x < count s a t u ∧ y < count s a t v ∧ 2*k ≤ u+v+2 := by
  obtain ⟨u,hu,one,next₁⟩ := cap.last small
  obtain ⟨v,hv,two,next₂⟩ := cap.last small'
  refine ⟨u,v,hu,hv,one,two,?_⟩
  by_contra! bad
  have := convex mono (show u+1+(v+1) ≤ 2*k by omega)
  omega

end Slots

end
end MultiplicationBudget.ShiftProfiles
