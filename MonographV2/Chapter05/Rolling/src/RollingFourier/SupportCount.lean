module
public import RollingFourier.Multiplicity

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset DiscreteFourier
noncomputable section
variable {A : Type} [Fintype A]

/-- All sums of at most h source entries have at most the sum of
source-cardinality powers possible integer values, without any size
bound on the pivots themselves. This provides the finite union range
for the actual empirical occupancy and convolution checks. -/
def possibleSums (x : A → ℤ) (h : ℕ) : Finset ℤ :=
  (range (h+1)).biUnion (fun j => (univ : Finset (Fin j → A)).image (samples x j))

theorem possible_sums_card (x : A → ℤ) (h : ℕ) :
    (possibleSums x h).card ≤ ∑ j ∈ range (h+1), (Fintype.card A)^j := by
  classical
  unfold possibleSums
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro j _
  exact card_image_le.trans (by simp)

theorem possible_sum_mem (x : A → ℤ) (h j : ℕ) (hj : j ≤ h) (p : Fin j → A) :
    samples x j p ∈ possibleSums x h := by
  classical
  unfold possibleSums
  exact mem_biUnion.2 ⟨j,mem_range.2 (by omega),mem_image.2 ⟨p,mem_univ _,rfl⟩⟩

end
end MultiplicationBudget.RollingFourier
