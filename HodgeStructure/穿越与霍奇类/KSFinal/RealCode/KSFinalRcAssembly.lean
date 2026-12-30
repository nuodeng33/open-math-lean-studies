import KSFinalRcLetters
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

namespace KSFinal
namespace RealCode

open RealPairs

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

def side (a : ι → Counts κ) : Counts ι := fun e => total (a e)
def separateAll (a b : ι → Counts κ) : ℕ := ∑ e, separate (a e) (b e)

theorem assembled (a b : ι → Counts κ) (aligned : ∀ e, Aligned (a e) (b e)) :
    ∃ k : Counts ι, (∀ e, Uses (a e) (b e) (level (a e) (b e)) (k e)) ∧
      (∑ e, level (a e) (b e)) = score (side a) (side b) ∧
      separateAll a b = score (side a) (side b) + 2*total k := by
  choose k hk using fun e => simultaneous (a e) (b e) (aligned e)
  refine ⟨k,fun e => (hk e).2.1,rfl,?_⟩
  change (∑ e, separate (a e) (b e)) = (∑ e, level (a e) (b e)) + 2 * ∑ e, k e
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => (hk e).1

/-- A global minimum, an attaining recipe and the exact distance from the
largest simultaneously visible weight. -/
theorem three_lengths (a b : ι → Counts κ) (aligned : ∀ e, Aligned (a e) (b e))
    (C : Finset (Choice ι)) (hC : C.Nonempty) (full : PairwiseFull C) :
    let u := side a
    let v := side b
    (∃ k : Counts ι, (∀ e, Uses (a e) (b e) (level (a e) (b e)) (k e)) ∧
      (∑ e, level (a e) (b e)) = score u v ∧
      separateAll a b = score u v + 2*total k) ∧
    (∀ (m : ℕ) (x y : Fin m → Counts ι),
      (∀ t, Letter C (x t) (y t)) →
      (∀ i, u i ≤ ∑ t, x t i) → (∀ i, v i ≤ ∑ t, y t i) → score u v ≤ m) ∧
    (∃ s ∈ C, (∀ t ∈ C, gain u v t ≤ gain u v s) ∧
       (∀ t ∈ C, distance (weight u v) s (winner u v) ≤
                  distance (weight u v) t (winner u v)) ∧
       score u v - gain u v s = distance (weight u v) s (winner u v)) := by
  dsimp only
  refine ⟨assembled a b aligned,?_,optimal_code _ _ C hC⟩
  intro m x y hx hy hz
  simpa using arbitrary_source full (side a) (side b) x y hx hy hz

end RealCode
end KSFinal
