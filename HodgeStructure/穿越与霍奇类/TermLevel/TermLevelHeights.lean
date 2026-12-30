import TermLevelEnds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Ring.Int

namespace TermLevel

variable {I J : Type*} [Fintype I] [Fintype J]

def pos (a : I → J → ℤ) (k : ℕ) (i : I) :=
  (Finset.univ.filter (fun j => (k:ℤ) < a i j)).card

theorem heights (a : I → J → ℤ) (k : ℕ) :
    ∑ i, pos a k i ≤ ∑ i, ∑ j, (a i j).natAbs := by
  apply Finset.sum_le_sum
  intro i _
  unfold pos
  have eq := Finset.sum_boole (R:=ℕ) (fun j => (k:ℤ) < a i j) Finset.univ
  simp only [Nat.cast_id] at eq
  rw [←eq]
  apply Finset.sum_le_sum
  intro j _
  split <;> omega

theorem enough (a : I → J → ℤ) {t : ℕ}
    (h : (∑ i, ∑ j, (a i j).natAbs) ≤ t) (k : ℕ) :
    (∑ i, pos a k i) ≤ t ∧ (∑ i, pos (fun i j => -a i j) k i) ≤ t := by
  refine ⟨(heights a k).trans h,(heights _ k).trans ?_⟩
  simpa using h

theorem hasEnds (a : I → J → ℤ)
    (h : (∑ i, ∑ j, (a i j).natAbs) < Fintype.card I * Fintype.card J) :
    ∃ i j, a i j = 0 := by
  by_contra! ht
  apply h.not_ge
  calc
    _ = ∑ _ : I, ∑ _ : J, (1:ℕ) := by simp
    _ ≤ _ := by
      refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
      have e := ht i j
      omega

end TermLevel
