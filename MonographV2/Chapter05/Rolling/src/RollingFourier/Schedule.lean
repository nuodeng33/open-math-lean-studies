module
public import RollingFourier.ProductCosts
public import Mathlib.Analysis.PSeries

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset
noncomputable section

/-- Actual window sizes from ROLLING-POOLS §2. The sum of all windows
is ≤LK/50, from the finite reciprocal-square sum, irrespective of depth. -/
def windowSize (L K : ℝ) (j : ℕ) : ℕ := ⌊L*K/(100*(j:ℝ)^2)⌋₊

theorem windows_total (L K : ℝ) (hL : 0 ≤ L) (hK : 0 ≤ K) (d : ℕ) :
    (∑ j ∈ Ioo 0 (d+1), (windowSize L K j:ℝ)) ≤ L*K/50 := by
  calc
    _ ≤ ∑ j ∈ Ioo 0 (d+1), L*K/(100*(j:ℝ)^2) :=
      sum_le_sum fun j _ => Nat.floor_le (by positivity)
    _ = L*K/100 * ∑ j ∈ Ioo 0 (d+1), ((j:ℝ)^2)⁻¹ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [div_mul_eq_div_div,div_eq_mul_inv]
    _ ≤ L*K/100 * 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa using (sum_Ioo_inv_sq_le (α := ℝ) 0 (d+1))
    _ = _ := by ring

/-- Once the original warm-up length has become ≤LK/5, every allocated
window fits within the available LK/4 gates, including the merge. -/
theorem schedule_fits (L K : ℝ) (hL : 0 ≤ L) (hK : 0 ≤ K) (d D : ℕ)
    (hwarm : ((d+1)*D:ℝ) ≤ L*K/5) :
    ((d+1)*D:ℝ) + (∑ j ∈ Ioo 0 (d+1), (windowSize L K j:ℝ)) ≤ L*K/4 := by
  have H := windows_total L K hL hK d
  linarith [mul_nonneg hL hK]

/-- The genuine candidate selection: if the near-2K cost window has
fewer than theta*G/8 qualifying gates, use the entire window instead.
When theta≤8, either branch has the stated candidate lower bound. -/
def candidateCount (G near : ℕ) (theta : ℝ) : ℕ :=
  if (near:ℝ) < theta*G/8 then G else near

theorem candidate_lower (G near : ℕ) (theta : ℝ) (ht : theta ≤ 8) :
    theta*G/8 ≤ (candidateCount G near theta:ℝ) := by
  unfold candidateCount
  split
  · have hg : (0:ℝ) ≤ G := by positivity
    linarith [mul_le_mul_of_nonneg_right ht hg]
  · exact le_of_not_gt ‹¬ (near:ℝ) < theta*G/8›

end
end MultiplicationBudget.RollingFourier
