module
public import RollingFourier.Transfer

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset
noncomputable section

/-- Compose backward transfer inequalities from the end to all sources.
Every multiplicative factor is at least one, so additive errors can be
put under the same product; no independence of distinct preparations is
used. -/
theorem backward_cost (I c e : ℕ → ℝ) (m : ℕ)
    (hc : ∀ j, 1 ≤ c j) (he : ∀ j, 0 ≤ e j)
    (hstep : ∀ j, I j ≤ c j * (I (j+1)+e j)) :
    I 0 ≤ (∏ j ∈ range m, c j) * (I m + ∑ j ∈ range m, e j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ,sum_range_succ]
    have hnon : 0 ≤ ∏ j ∈ range m, c j := prod_nonneg fun _ _ => (hc _).trans' zero_le_one
    have hsum : 0 ≤ ∑ j ∈ range m, e j := sum_nonneg fun _ _ => he _
    have hfactor : (∑ j ∈ range m, e j) ≤ c m * (∑ j ∈ range m, e j) := by
      simpa using mul_le_mul_of_nonneg_right (hc m) hsum
    calc
      I 0 ≤ (∏ j ∈ range m, c j) * (I m + ∑ j ∈ range m, e j) := ih
      _ ≤ (∏ j ∈ range m, c j) *
          (c m * (I (m+1)+e m) + c m * (∑ j ∈ range m, e j)) := by
            exact mul_le_mul_of_nonneg_left (add_le_add (hstep m) hfactor) hnon
      _ = _ := by ring

end
end MultiplicationBudget.RollingFourier
