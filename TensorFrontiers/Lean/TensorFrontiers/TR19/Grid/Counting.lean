module

public import TensorFrontiers.TR19.Grid.Finite

/-!
# Sizes of the two finite grids

The counts measure the full search before exploiting any sign, scaling, or
permutation symmetries.
-/

@[expose] public section

set_option autoImplicit false

namespace TensorFrontiers.TR19.Grid

private def box (ι : Type) [Fintype ι] [DecidableEq ι] (K : ℕ) : Finset (ι → ℤ) :=
  (Finset.Icc (fun _ : ι => -(K : ℤ)) (fun _ => (K : ℤ))).erase 0

private theorem card_box (ι : Type) [Fintype ι] [DecidableEq ι] (K : ℕ) :
    (box ι K).card = (2 * K + 1) ^ Fintype.card ι - 1 := by
  have hz : (0 : ι → ℤ) ∈ Finset.Icc (fun _ => -(K : ℤ)) (fun _ => (K : ℤ)) :=
    Finset.mem_Icc.mpr ⟨fun _ => neg_nonpos.mpr (Int.natCast_nonneg _), fun _ => Int.natCast_nonneg _⟩
  have hi : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by
    rw [Int.card_Icc]
    omega
  rw [box, Finset.card_erase_of_mem hz, Pi.card_Icc]
  simp [hi]

variable {d : ℕ} (n : Fin d → ℕ)

theorem card_tensors (K : ℕ) :
    (tensors n K).card = (2 * K + 1) ^ (∏ i, n i) - 1 := by
  simpa [box, tensors, Index, Fintype.card_pi] using card_box (Index n) K

private theorem inputs_boxes (K : ℕ) :
    inputs n K = Fintype.piFinset (fun i => box (Fin (n i)) K) := by
  ext y
  rw [mem_inputs, Fintype.mem_piFinset]
  simp only [box, Finset.mem_erase, Finset.mem_Icc, Pi.le_def, abs_le, forall_and]

theorem card_inputs (K : ℕ) :
    (inputs n K).card = ∏ i, ((2 * K + 1) ^ n i - 1) := by
  rw [inputs_boxes, Fintype.card_piFinset]
  simp only [card_box, Fintype.card_fin]

end TensorFrontiers.TR19.Grid
