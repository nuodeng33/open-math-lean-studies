import ConeActionWeights

namespace ConeAction

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

noncomputable def flux (f : Density X) (x : X) :=
  f.χ x * f.ω x + f.dχ x * f.w x

theorem integrated_loss (f : Density X) (he : Integrable f.ω μ) (hc : Integrable (flux f) μ) :
    Integrable (loss f) μ ∧
    ∫ x, loss f x ∂μ = (∫ x, f.ω x ∂μ) - ∫ x, flux f x ∂μ :=
  ⟨he.sub hc, integral_sub he hc⟩

theorem integrated_ge (f : Density X) (he : Integrable f.ω μ) (hc : Integrable (flux f) μ) :
    (∫ x, flux f x ∂μ) ≤ ∫ x, f.ω x ∂μ := by
  have h := integral_nonneg (μ := μ) (loss_ge_zero f)
  rwa [(integrated_loss f he hc).2, sub_nonneg] at h

theorem integrated_gt (f : Density X) (he : Integrable f.ω μ) (hc : Integrable (flux f) μ)
    (hexit : 0 < μ {x | f.χ x < 1 ∧ 0 < f.ω x}) :
    (∫ x, flux f x ∂μ) < ∫ x, f.ω x ∂μ := by
  have h := (integral_pos_iff_support_of_nonneg (loss_ge_zero f)
    (integrated_loss f he hc).1).2 (lt_of_lt_of_le hexit (measure_mono (active_subset f)))
  rwa [(integrated_loss f he hc).2, sub_pos] at h

end ConeAction
