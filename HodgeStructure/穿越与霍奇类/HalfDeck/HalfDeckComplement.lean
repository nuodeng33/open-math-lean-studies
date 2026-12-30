import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

namespace HalfDeck

def target (d m : ℕ) := (d*m+1)/2

variable {d m : ℕ}
def flips (m : ℕ) (x : Fin d → ℕ) (i : Fin d) := m-x i

theorem cost (x : Fin d → ℕ) (h : ∀ i, x i ≤ m) :
    (∑ i, x i) + (∑ i, flips m x i) = d*m := by
  rw [←Finset.sum_add_distrib]
  simp [flips,Nat.add_sub_of_le (h _)]

theorem choose (x : Fin d → ℕ) (h : ∀ i, x i ≤ m) :
    (∑ i, x i) ≤ target d m ∨ (∑ i, flips m x i) ≤ target d m := by
  have t := cost x h
  unfold target
  omega

theorem twice (hd : 2≤d) (m : ℕ) : m ≤ target d m := by
  have b := Nat.mul_le_mul_right m hd
  unfold target
  omega

theorem alone (m : ℕ) : m/2 ≤ target 1 m ∧ m-m/2 ≤ target 1 m := by
  unfold target
  omega

theorem range (h : 2*(d*m)≤21) : target d m ≤ 5 ∧ 2*target d m+1 ≤ 11 := by
  unfold target
  omega

theorem extend (P : (Fin d → ℕ) → Prop)
    (low : ∀ x, (∀ i, x i ≤ m) → (∑ i, x i) ≤ target d m → P x)
    (duality : ∀ x, (∀ i, x i ≤ m) → P (flips m x) → P x)
    (x : Fin d → ℕ) (h : ∀ i, x i ≤ m) : P x := by
  rcases choose x h with t|t
  · exact low _ h t
  · exact duality _ h (low _ (fun i => Nat.sub_le _ _) t)

end HalfDeck
