import SevenDirectionCellIntegration
import SevenActualFailureLIntegral
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 1800000
attribute [local irreducible] actualParamMixture actualSevenFailureUpper

/-- Exact original sign-dependent cost on one physical t/k cell,
with the original weighted failure at its actual parameters. -/
def actualSignCellIntegral (n k:ℕ) (σ sγ sΔ:ℝ) : ℝ≥0∞ :=
  ∫⁻ p:ℝ×ℝ,ENNReal.ofReal (p.1^2)*
    ENNReal.ofReal (812-actualParamMixture (n+1) k σ sγ sΔ p.1 p.2)
      ∂actualTKCellMeasure n k

theorem actualSignCellIntegral_integrand_measurable (n k:ℕ) (σ sγ sΔ:ℝ) :
    Measurable (fun p:ℝ×ℝ=>ENNReal.ofReal (p.1^2)*
      ENNReal.ofReal (812-actualParamMixture (n+1) k σ sγ sΔ p.1 p.2)) :=
  (measurable_fst.pow_const _).ennreal_ofReal.mul
    (measurable_const.sub (actualParamMixture_joint (n+1) k σ sγ sΔ)).ennreal_ofReal

theorem actualSignCellIntegral_nested (n k:ℕ) (σ sγ sΔ:ℝ) :
    actualSignCellIntegral n k σ sγ sΔ =
      ∫⁻ t in Ioc (sevenTGrid n) (sevenTGrid (n+1)), ENNReal.ofReal (t^2)*
        ∫⁻ κ in Ioc (sevenKGrid k) (sevenKGrid (k+1)),
          ENNReal.ofReal (812-actualParamMixture (n+1) k σ sγ sΔ t κ) := by
  unfold actualSignCellIntegral actualTKCellMeasure
  rw [lintegral_prod _ (actualSignCellIntegral_integrand_measurable n k σ sγ sΔ).aemeasurable]
  apply lintegral_congr
  intro t
  change (∫⁻ κ in Ioc (sevenKGrid k) (sevenKGrid (k+1)), ENNReal.ofReal (t^2)*
    ENNReal.ofReal (812-actualParamMixture (n+1) k σ sγ sΔ t κ)) = _
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The exact finite sum of the literal t/k cells is exactly the
already doubly verified original analytic strict upper integral. -/
theorem actualSignCellIntegral_total (σ sγ sΔ:ℝ) :
    (ENNReal.ofReal (2/820:ℝ)) * ∑ n∈Finset.range 24,∑ k∈Finset.range 288,
      actualSignCellIntegral n k σ sγ sΔ = ENNReal.ofReal (actualSevenFailureUpper σ sγ sΔ) := by
  rw [actualSevenFailureUpper_lintegral]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  simp_rw [actualSignCellIntegral_nested]
  have hm:∀ k:ℕ, Measurable (fun t:ℝ=>ENNReal.ofReal (t^2)*
      ∫⁻ κ in Ioc (sevenKGrid k) (sevenKGrid (k+1)),
       ENNReal.ofReal (812-actualParamMixture (n+1) k σ sγ sΔ t κ)) := by
    intro k
    exact (measurable_id.pow_const _).ennreal_ofReal.mul
      ((measurable_const.sub (actualParamMixture_joint (n+1) k σ sγ sΔ)).ennreal_ofReal.lintegral_prod_right')
  rw [←lintegral_finsetSum _ (fun k _=>hm k)]
  apply lintegral_congr
  intro t
  rw [Finset.mul_sum]

#print axioms actualSignCellIntegral_nested
#print axioms actualSignCellIntegral_total
end
end ChapterSixVolume
