module

public import StableProfiles.Totals

@[expose] public section
namespace MultiplicationBudget.StableProfiles
open ReverseBounds LocalFlags Finset MeasureTheory
noncomputable section

open Variations CutRanks

/-- The input uses the full old pivot sets, including those
obtained between selected gates. No selection condition is
imposed on those intervening steps. -/
theorem of_ordinary {K : Type} [Field K] [CharZero K] {P : Route K}
    (s : Finset ℕ) (g : ℕ → Row) (D : ℕ → Finset ℕ) (c : ℕ → ℝ)
    (keep : ∀ i ∈ s, ∀ j ∈ s, j < i → (g j).z ∈ D i)
    (chosen : ∀ i ∈ s, ∃ b, Selection P i (D i) (g i).a b (g i).z ∧
      (charge (D i) (g i).a b (g i).z : ℝ) ≤ c i) :
    ∃ A : Sample, A.s = s ∧ A.g = g ∧ A.old = D ∧ A.c = c := by
  refine ⟨⟨s,g,D,c,?_,keep,?_⟩,rfl,rfl,rfl,rfl⟩
  · intro i hi
    obtain ⟨_,h,_⟩ := chosen i hi
    exact h.fresh
  intro i hi
  obtain ⟨_,h,bound⟩ := chosen i hi
  exact le_trans (Nat.cast_le.mpr h.compare) bound

/-- Two finite estimates before imposing any flatness hypothesis.
The first controls every terminal interval in one sum. The second
controls deviations of the entire future, even on wide rows. -/
theorem Sample.estimates (P : Sample) :
    (∫ t, P.rims t^2) + (∫ t, P.field t^2) ≤ P.costSum+2*P.N ∧
    (∑ i ∈ P.s, ∑ j ∈ P.post i, (P.g i).dev (P.g j)) ≤
      P.costSum+P.N-(∫ t, P.field t^2) + 2*∑ i ∈ P.s, (P.g i).h*P.Q i := by
  constructor
  · linarith only [P.budget,P.rim_budget]
  apply P.future.trans
  rw [sum_add_distrib,mul_sum]
  apply add_le_add P.budget
  exact le_of_eq (sum_congr rfl fun _ _ => mul_assoc ..)

end
end MultiplicationBudget.StableProfiles
