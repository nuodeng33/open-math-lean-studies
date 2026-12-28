module

public import StructureCompetition.SignedGluing.ScalarSmall

/-!
# The signed scalar estimate before changing outputs

SIGNED-GLUING.md §4. For large losses use zero in the closed cone.
For small losses pass to the infimum without assuming an optimal
five-product program exists.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable (d : Witness)

theorem Witness.at_price {c : ℝ} (hc : c ∈ prices d.code) :
    markedCost (coefficients d.output) ≤ c * d.loss := by
  obtain ⟨S,K,δ,M,h,hx,b,rfl⟩ := hc
  rcases lt_or_ge (epsilon d.family) δ with he|he
  · exact (Witness.small_loss h hx b he).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) d.loss_nonneg)
  apply (markedCost_norm _).trans
  have hn := h.eta _ (hx false) d.P (d.test false)
  have hm := large_rate h.one hn h.positive h.short he (zero_le_one.trans b.one)
  exact b.output_norm.trans (hm.trans (mul_le_mul_of_nonneg_right (le_max_right ..) d.loss_nonneg))

theorem Witness.value_bound :
    markedCost (coefficients d.output) ≤ weight d.code * d.loss := by
  have hn := d.ready_code.nonempty
  rcases d.loss_nonneg.eq_or_lt with hz|hp
  · obtain ⟨c,hc⟩ := hn
    have h := d.at_price hc
    rw [← hz,mul_zero] at h ⊢
    exact h
  rw [← div_le_iff₀ hp]
  exact le_csInf hn (fun _ hc => (div_le_iff₀ hp).mpr (d.at_price hc))

theorem Witness.zero_lift (hz : epsilon d.family = 0) :
    coefficients d.output ∈ closure markedImage := by
  have h := d.value_bound
  rw [Witness.loss,hz,rate_zero,mul_zero] at h
  rw [markedCost,Metric.infDist_closure] at h
  exact (Metric.mem_closure_iff_infDist_zero marked_nonempty).mpr
    (le_antisymm h Metric.infDist_nonneg)

end
end StructureCompetition.SignedGluing
