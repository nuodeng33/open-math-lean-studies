module

public import LogRank.SlotSmoothBound

/-! A coordinate is easy when a reindexing that preserves it has
positive trace and a small smoothing error relative to that trace. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceWeight

open Finset Matrix Angle StatePick SlotEntropy PairLaw Real
open scoped Classical

variable {X D I : Type} {m k : ℕ} [Fintype I] [Fintype D] [Nonempty D]
    {M : ℝ}

def total [Fintype X] (α : Matrix X I ℝ) : ℝ := (density α).trace

def Easy (M : ℝ) (α : Matrix (Fin m → D) I ℝ) (q : Fin m) : Prop :=
  ∃ p : (Fin m → D) → (Fin m → D), (∀ x, p x q = x q) ∧
    0 < total (α.submatrix p id) ∧
    SlotSmooth.error M (α.submatrix p id) (child (α.submatrix p id) q) ≤
      total (α.submatrix p id)/16384

end LogRank.ChoiceWeight
