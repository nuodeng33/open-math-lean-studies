import SevenActualJointResidualIndicator
import SevenGenericJointFamilyTonelli
import SevenTTotalActual
import SevenOriginalAnchorJointFailure
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2200000
attribute [local irreducible] actualTKCellFamilyIndicator originalPrefixBad37

/-- The exact original real t/k integration cell with its two ordinary
Lebesgue factors. -/
def actualTKCellMeasure (n k:ℕ) : Measure (ℝ×ℝ) :=
  (volume.restrict (Ioc (sevenTGrid n) (sevenTGrid (n+1)))).prod
    (volume.restrict (Ioc (sevenKGrid k) (sevenKGrid (k+1))))

instance actualTKCellMeasure_finite (n k:ℕ) : IsFiniteMeasure (actualTKCellMeasure n k) := by
  unfold actualTKCellMeasure
  let : IsFiniteMeasure (volume.restrict (Ioc (sevenTGrid n) (sevenTGrid (n+1)))) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure (volume.restrict (Ioc (sevenKGrid k) (sevenKGrid (k+1)))) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  infer_instance

/-- The actual directional cost integrated over one original cell.
This is precisely the transformed failure indicator times t². -/
def actualDirectionCellCost (n k:ℕ) (sγ sΔ:ℝ) (z:Fin 37→ℝ) : ℝ≥0∞ :=
  ∫⁻ p:ℝ×ℝ,ENNReal.ofReal (p.1^2) * actualTKCellFamilyIndicator n k sγ sΔ (p,z)
    ∂actualTKCellMeasure n k

private theorem directionCellIntegrand_measurable (n k:ℕ) (sγ sΔ:ℝ) :
    Measurable (fun p:(ℝ×ℝ)×(Fin 37→ℝ)=>ENNReal.ofReal (p.1.1^2)*
      actualTKCellFamilyIndicator n k sγ sΔ p) := by
  exact ((measurable_fst.comp measurable_fst).pow_const 2).ennreal_ofReal.mul
    (actualTKCellFamilyIndicator_measurable n k sγ sΔ)

theorem actualDirectionCellCost_measurable (n k:ℕ) (sγ sΔ:ℝ) :
    Measurable (actualDirectionCellCost n k sγ sΔ) :=
  (directionCellIntegrand_measurable n k sγ sΔ).lintegral_prod_left'

/-- The actual normalized direction integral may be moved inside each
original t/k cell and becomes the actual original mixed prefix failure
probability. No independence of the failure event itself is assumed. -/
theorem actualDirectionCellCost_integral (a:Fin 37) (n k:ℕ) (sγ sΔ:ℝ) :
    (∫⁻ z,actualDirectionCellCost n k sγ sΔ z ∂Measure.pi (originalAnchorLaw a)) =
      ∫⁻ t in Ioc (sevenTGrid n) (sevenTGrid (n+1)),
      ∫⁻ κ in Ioc (sevenKGrid k) (sevenKGrid (k+1)),
        ENNReal.ofReal (t^2)*((Measure.pi (originalAnchorLaw a))
          (originalPrefixBad37 (n+1) k (sγ*t^2) (sΔ*t*κ))) := by
  let μ : Measure (Fin 37→ℝ) := Measure.pi (originalAnchorLaw a)
  let η := actualTKCellMeasure n k
  let F := actualTKFamily n k sγ sΔ
  let w : (ℝ×ℝ) → ℝ≥0∞ := fun p => ENNReal.ofReal (p.1^2)
  have hF : MeasurableSet (jointFamily F) := actualTKFamily_joint_measurable n k sγ sΔ
  have hw : Measurable w := (measurable_fst.pow_const 2).ennreal_ofReal
  have h := jointFamily_weighted_tonelli F w η μ hF hw
  have hm := jointFamily_weighted_mass_measurable F w μ hF hw
  unfold actualDirectionCellCost actualTKCellFamilyIndicator
  change (∫⁻ z,∫⁻ p:ℝ×ℝ, w p * jointFamilyIndicator F (p,z) ∂η ∂μ) = _
  rw [h]
  unfold η actualTKCellMeasure
  rw [lintegral_prod _ hm.aemeasurable]
  simp only [w, μ, F, actualTKFamily]

#print axioms actualDirectionCellCost_measurable
#print axioms actualDirectionCellCost_integral
end
end ChapterSixVolume
