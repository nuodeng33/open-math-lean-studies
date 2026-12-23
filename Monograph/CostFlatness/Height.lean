module

public import CostFlatness.Flat

@[expose] public section
namespace MultiplicationBudget.CostFlatness
open ReverseBounds StableProfiles Finset MeasureTheory Filter
noncomputable section

namespace Flat

variable {P : Sample} {K u : ℝ} {e : ℝ → ℝ} (h : Flat P K u e)
include h

lemma cross : Integrable (fun t => P.field t * e t) :=
  integrable_cross P.total_integral.aestronglyMeasurable h.measurable P.field_sq h.square

lemma field_error : (∫ t, P.field t * e t) ≤ 2*tol P K u :=
  young P.total_integral.aestronglyMeasurable h.measurable P.field_sq h.square
    h.positive h.control h.error_bound

lemma small_error : (∫ t, e t^2) ≤ 3*(P.N*K) := by
  have le := h.error_bound.trans (mul_le_of_le_one_left h.room
    (pow_le_one₀ h.positive.le h.small))
  linarith only [le,h.room]

lemma field_rims : (∫ t, P.field t * P.rims t) ≤ 2*tol P K u :=
  young P.total_integral.aestronglyMeasurable P.rims_integral.aestronglyMeasurable
    P.field_sq P.rims_sq h.positive h.control h.rims_bound

lemma error_rims : (∫ t, e t * P.rims t) ≤ 2*tol P K u :=
  young h.measurable P.rims_integral.aestronglyMeasurable h.square P.rims_sq
    h.positive h.small_error h.rims_bound

/-- No condition on the shape or gaps of the support. -/
theorem height : K*P.heightSum ≤ 128*tol P K u := by
  have first := integrable_cross P.total_integral.aestronglyMeasurable
    P.rims_integral.aestronglyMeasurable P.field_sq P.rims_sq
  have next := integrable_cross h.measurable P.rims_integral.aestronglyMeasurable
    h.square P.rims_sq
  have le : (∫ t, K*P.rims t) ≤ ∫ t, P.field t*P.rims t + e t*P.rims t := by
    apply integral_mono_ae (P.rims_integral.const_mul _) (first.add next)
    filter_upwards [h.cover] with t ht
    change K*P.rims t ≤ P.field t*P.rims t + e t*P.rims t
    rcases ht with z|p
    · have zero := le_antisymm ((P.rims_le t).trans z.le) (P.rims_pos t)
      rw [zero,mul_zero,mul_zero,mul_zero,add_zero]
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [(abs_le.mp p).1]) (P.rims_pos _)
  rw [integral_const_mul,integral_add first next,P.rims_mass] at le
  linarith only [le,h.field_rims,h.error_rims]

end Flat

end
end MultiplicationBudget.CostFlatness
