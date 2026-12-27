import SevenTKBadCover
import SevenAnchorWeights
import Mathlib.MeasureTheory.Constructions.Pi
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 1500000

/-- The new explicit anchor indexing is exactly the previously fixed
original seven-volume coefficient order. -/
theorem originalSevenWeight_eq_sevenWeights : ∀ i:Fin 37,originalSevenWeight i=sevenWeights i := by
  decide +kernel

/-- Exact normalization of the two physical high coordinates. c is here
the normalized Y42/22; the physical row39 subtraction is 20 R² c gamma.
No substitute coordinates or approximate reconstruction are used. -/
theorem sevenTK_normalized_high (R c σ τ:ℝ) (hR:0<R) (x:Fin 2→ℝ) :
    let y:=sevenTKChart R (20*R^2*c) σ τ x
    y 0/R^3=σ*(x 0)^2 ∧
      (y 1-20*R^2*c*y 0)/R^5=τ*x 0*x 1 := by
  constructor
  · change σ*R^3*(x 0)^2/R^3=σ*(x 0)^2
    field_simp [hR.ne']
  · change ((20*R^2*c)*σ*R^3*(x 0)^2+τ*R^5*x 0*x 1-
        20*R^2*c*(σ*R^3*(x 0)^2))/R^5=τ*x 0*x 1
    field_simp [hR.ne']
    ring

/-- The true two-coordinate parameter domain has the exact product
Lebesgue integral, using the actual Pi-to-pair measurable equivalence
rather than assuming Fubini for unproved coordinates. -/
theorem sevenTKOuter_lintegral_product (f:ℝ→ℝ→ℝ≥0∞)
    (hf:Measurable (fun p:ℝ×ℝ=>f p.1 p.2)) :
    (∫⁻ x in sevenTKOuterDomain,f (x 0) (x 1)) =
      ∫⁻ t in Ioo (0:ℝ) (707107/1000000),
        ∫⁻ κ in Ico (0:ℝ) (1/10), f t κ := by
  let e: (Fin 2→ℝ) ≃ᵐ (ℝ×ℝ) := MeasurableEquiv.finTwoArrow
  have hp:MeasurePreserving e volume volume:=volume_preserving_finTwoArrow ℝ
  have hdom:sevenTKOuterDomain=e ⁻¹' (Ioo (0:ℝ) (707107/1000000) ×ˢ Ico (0:ℝ) (1/10)) := by
    ext x
    change (0<x 0 ∧ x 0<707107/1000000 ∧ 0≤x 1 ∧ x 1<1/10) ↔
      ((0<x 0 ∧ x 0<707107/1000000) ∧ (0≤x 1 ∧ x 1<1/10))
    tauto
  rw [hdom]
  change (∫⁻ x in e ⁻¹' (Ioo (0:ℝ) (707107/1000000) ×ˢ Ico (0:ℝ) (1/10)),
      (fun p:ℝ×ℝ=>f p.1 p.2) (e x)) = _
  rw [hp.setLIntegral_comp_preimage_emb e.measurableEmbedding (fun p:ℝ×ℝ=>f p.1 p.2)]
  change (∫⁻ b in Ioo (0:ℝ) (707107/1000000) ×ˢ Ico (0:ℝ) (1/10), f b.1 b.2 ∂(volume.prod volume)) = _
  rw [←Measure.prod_restrict]
  exact lintegral_prod _ hf.aemeasurable

#print axioms originalSevenWeight_eq_sevenWeights
#print axioms sevenTK_normalized_high
#print axioms sevenTKOuter_lintegral_product
end
end ChapterSixVolume
