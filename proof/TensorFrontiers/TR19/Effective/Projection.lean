module

public import TensorFrontiers.TR19.Effective.Projection.Sweep

/-! A natural-number bound for the full sign projection, independent of the variable labels. -/

@[expose] public section
set_option autoImplicit false

open TensorFrontiers.Exact StructureCompetition.RealProjection Polynomial
open scoped Polynomial

namespace TensorFrontiers.TR19.Effective

namespace Projection

/-- Bound every projection with at most the given number of degree layers.
Within a layer, the number of available pivots is at most the row count. -/
def layersBound : ℕ → ℕ → ℕ
  | 0 => fun b => b
  | d + 1 => fun b => max b (sweepBound (layersBound d) b b)

variable {ι : Type} {b : ℕ} {S : Finset (ZPoly ι)[X]}

private theorem constants (h : Rows b S) : Family b (layers 0 S) := by
  let _ : DecidableEq (ZPoly ι) := Classical.typeDecidableEq _
  rw [layers]
  refine ⟨Finset.card_image_le.trans h.1,?_⟩
  intro z hz
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
  exact (h.2 p hp).2 0

theorem layers_family (d : ℕ) {j : ℕ} (hj : j ≤ d) (h : Rows b S) :
    Family (layersBound d b) (layers j S) := by
  induction d generalizing b S j with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hj, layersBound]
    exact constants h
  | succ d ih =>
    rw [layersBound]
    cases j with
    | zero => exact (constants h).mono (le_max_left ..)
    | succ j =>
      rw [layers]
      apply Family.mono _ (le_max_right ..)
      exact sweep_family (fun h' => ih (Nat.le_of_succ_le_succ hj) h') _ _ (layer_card h _) h

end Projection

/-- Simultaneous bound on the number of projected tests and the cost of
each test, computed solely from the input row bound. -/
def projectBound (b : ℕ) : ℕ :=
  Projection.layersBound b (Projection.padBound b)

theorem project_bound {ι : Type} {b : ℕ} {S : Finset (ZPoly ι)[X]} (h : Rows b S) :
    Family (projectBound b) (Exact.projectOut S) := by
  have hd : S.sup natDegree ≤ b := Finset.sup_le fun p hp => (h.2 p hp).1
  exact Projection.layers_family b hd (Projection.pad_rows h)

end TensorFrontiers.TR19.Effective
