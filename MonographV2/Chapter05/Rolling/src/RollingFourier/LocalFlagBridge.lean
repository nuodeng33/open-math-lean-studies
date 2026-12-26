module
public import RollingFourier.Warmup
public import LocalFlags.Main

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset CutRanks Variations Specialization ProjectiveSections LocalFlags
noncomputable section

variable {K : Type} [Field K] [CharZero K]

/-- Actual LOCAL-FLAG ordinary gates in a finite consecutive warm-up
block imply its doubling; the abstract large-pivot implication is
discharged by Selection.large, and the fresh pivot by Selection.fresh.
No oracle for the threshold comparison is assumed. The remaining
construction must use local_flag to produce these selections at the
actual available gate indices, including intervening extensions. -/
theorem local_flag_warmup (P : Route K) (k D M : ℕ)
    (S : ℕ → Finset ℕ) (a b z : ℕ → ℕ)
    (hselect : ∀ i < D, Selection P (k+i) (S i) (a i) (b i) (z i))
    (hP : ∀ i < D, S (i+1) = insert (z i) (S i))
    (hcost : ∀ i < D, P.loss ⊤ (k+i) < D)
    (hstart : D ≤ ((S 0).filter fun j => M ≤ j).card) :
    D ≤ ((S D).filter fun j => 2*M ≤ j).card := by
  apply warmup_finite_doubles S z D M hP
    (fun i hi => (hselect i hi).fresh) _ hstart
  intro i hi N hn
  exact ((hselect i hi).large (hcost i hi) hn).2

end
end MultiplicationBudget.RollingFourier
