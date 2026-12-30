import KSFinalSnEdge
import Mathlib.Algebra.BigOperators.Fin

namespace KSFinal
namespace SpinNorm

/-- Columns are the four Hadamard vectors and their companions.
The first coordinate of all eight columns is +1. -/
def observed (x y : Bag) : Bag :=
  ![x 0+x 1+x 2+x 3+y 0+y 1+y 2+y 3,
    x 0+x 1-x 2-x 3-y 0-y 1+y 2+y 3,
    x 0-x 1+x 2-x 3-y 0+y 1-y 2+y 3,
    x 0-x 1-x 2+x 3-y 0+y 1+y 2-y 3]

theorem total_four (x : Bag) : total x = x 0 + x 1 + x 2 + x 3 := by
  simp [total, Slot, Fin.sum_univ_succ]
  ring

theorem observed_iff (x y : Bag) : observed x y = 0 ↔ ∃ d : ℤ, Tied d x y := by
  constructor
  · intro h
    have e (i : Slot) := congrFun h i
    have a := e 0
    have b := e 1
    have c := e 2
    have d := e 3
    simp [observed] at a b c d
    refine ⟨y 0-x 0,?_,?_⟩
    · intro i; fin_cases i <;> simp <;> omega
    · rw [total_four]; omega
  · rintro ⟨d, h, v⟩
    rw [total_four] at v
    funext i
    fin_cases i <;> simp [observed,h] <;> omega

theorem observed_recipe {S T : Mask} {x y : Bag} (l : Rich S) (r : Rich T)
    (balanced : observed x y = 0) (sx : Supported S x) (sy : Supported T y) :
    Cup 6 x y ∧ ∃ k : ℤ, Paid S T k x y ∧
      2*k = max (mass x) (mass y) ∧ ∀ k' : ℤ, Paid S T k' x y → k ≤ k' := by
  obtain ⟨_,h⟩ := (observed_iff x y).mp balanced
  exact minimum_and_degree l r h sx sy

theorem missing_source :
    observed (diff 0 2) (unitAt 0) = observed 0 (unitAt 2) ∧
    (∀ i : Slot, observed 0 (unitAt 2) ≠ observed (unitAt i) 0) ∧
    (∀ i : Slot, firstTwo i → observed 0 (unitAt 2) ≠ observed 0 (unitAt i)) ∧
    (∀ i : Slot, observed 0 (unitAt 2) ≠ -observed (unitAt i) 0) ∧
    (∀ i : Slot, observed 0 (unitAt 2) ≠ -observed 0 (unitAt i)) := by
  unfold firstTwo
  decide

end SpinNorm
end KSFinal
