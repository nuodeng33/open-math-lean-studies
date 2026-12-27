import SevenGenericJointFamily
open MeasureTheory Set
open scoped ENNReal
namespace ChapterSixVolume
noncomputable section
universe u v
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
variable (F : X → Set Y) (w : X → ℝ≥0∞)

theorem jointFamily_section_measurable (hF : MeasurableSet (jointFamily F)) (x : X) :
    MeasurableSet (F x) := hF.preimage measurable_prodMk_left

theorem jointFamily_weighted_integrand_measurable (hF : MeasurableSet (jointFamily F))
    (hw : Measurable w) : Measurable (fun p : X × Y => w p.1 * jointFamilyIndicator F p) :=
  (hw.comp measurable_fst).mul (jointFamilyIndicator_measurable F hF)

theorem jointFamily_weighted_section_integral (μ : Measure Y)
    (hF : MeasurableSet (jointFamily F)) (x : X) :
    (∫⁻ y, w x * jointFamilyIndicator F (x,y) ∂μ) = w x * μ (F x) := by
  have hs := jointFamily_section_measurable F hF x
  simp_rw [jointFamilyIndicator_section]
  rw [lintegral_const_mul _ (measurable_const.indicator hs)]
  change w x * (∫⁻ y, (F x).indicator (1 : Y → ℝ≥0∞) y ∂μ) = _
  rw [lintegral_indicator_one hs]

theorem jointFamily_weighted_mass_measurable (μ : Measure Y) [SFinite μ]
    (hF : MeasurableSet (jointFamily F)) (hw : Measurable w) :
    Measurable (fun x => w x * μ (F x)) := by
  have h := (jointFamily_weighted_integrand_measurable F w hF hw).lintegral_prod_right' (ν:=μ)
  simpa only [jointFamily_weighted_section_integral F w μ hF] using h

theorem jointFamily_weighted_tonelli (η : Measure X) (μ : Measure Y) [SFinite η] [SFinite μ]
    (hF : MeasurableSet (jointFamily F)) (hw : Measurable w) :
    (∫⁻ y, ∫⁻ x, w x * jointFamilyIndicator F (x,y) ∂η ∂μ) =
      ∫⁻ x,w x * μ (F x) ∂η := by
  have h := jointFamily_weighted_integrand_measurable F w hF hw
  have hm : Measurable (Function.uncurry (fun (y:Y) (x:X) => w x * jointFamilyIndicator F (x,y))) :=
    h.comp measurable_swap
  rw [lintegral_lintegral_swap (μ:=μ) (ν:=η)
    (f:=fun (y:Y) (x:X) => w x * jointFamilyIndicator F (x,y)) hm.aemeasurable]
  simp_rw [jointFamily_weighted_section_integral F w μ hF]

#print axioms jointFamily_section_measurable
#print axioms jointFamily_weighted_integrand_measurable
#print axioms jointFamily_weighted_section_integral
#print axioms jointFamily_weighted_mass_measurable
#print axioms jointFamily_weighted_tonelli
end
end ChapterSixVolume
