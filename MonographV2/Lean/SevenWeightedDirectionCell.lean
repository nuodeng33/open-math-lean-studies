import SevenDirectionCellIntegration
import SevenOriginalAnchorFailureENNReal
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2100000
attribute [local irreducible] actualDirectionCellCost actualParamMixture originalPrefixBad37

/-- Actual normalized mixed prefix failure section, as a jointly
measurable function of the original two high chart parameters. -/
theorem actualTKCellMass_measurable (a:Fin 37) (n k:ℕ) (sγ sΔ:ℝ) :
    Measurable (fun p:ℝ×ℝ=>(Measure.pi (originalAnchorLaw a))
      (originalPrefixBad37 (n+1) k (sγ*p.1^2) (sΔ*p.1*p.2))) := by
  let F := actualTKFamily n k sγ sΔ
  let μ : Measure (Fin 37→ℝ) := Measure.pi (originalAnchorLaw a)
  have hF : MeasurableSet (jointFamily F) := actualTKFamily_joint_measurable n k sγ sΔ
  have h := jointFamily_weighted_mass_measurable F (fun _ => (1:ℝ≥0∞)) μ hF measurable_const
  simpa only [one_mul, F, μ, actualTKFamily] using h

private theorem actualDirectionCellCost_integral_product (a:Fin 37) (n k:ℕ) (sγ sΔ:ℝ) :
    (∫⁻ z,actualDirectionCellCost n k sγ sΔ z ∂Measure.pi (originalAnchorLaw a)) =
      ∫⁻ p:ℝ×ℝ, ENNReal.ofReal (p.1^2)*((Measure.pi (originalAnchorLaw a))
        (originalPrefixBad37 (n+1) k (sγ*p.1^2) (sΔ*p.1*p.2))) ∂actualTKCellMeasure n k := by
  rw [actualDirectionCellCost_integral]
  unfold actualTKCellMeasure
  have h:Measurable (fun p:ℝ×ℝ=>ENNReal.ofReal (p.1^2)*((Measure.pi (originalAnchorLaw a))
    (originalPrefixBad37 (n+1) k (sγ*p.1^2) (sΔ*p.1*p.2)))) :=
    (measurable_fst.pow_const _).ennreal_ofReal.mul (actualTKCellMass_measurable a n k sγ sΔ)
  rw [lintegral_prod _ h.aemeasurable]

/-- Exact total of the real original non-row42 and row42 weighted failure
costs in a grid cell. The normalized direction distribution is the
original anchor mixture, and the fair row42 sign average is exact. -/
theorem actualWeightedDirectionCell_integral (n k:ℕ) (sγ sΔ:ℝ) :
    (∑ a:Fin 37,ENNReal.ofReal (originalSevenWeight a:ℝ)*
      (∫⁻ z,actualDirectionCellCost n k sγ sΔ z ∂Measure.pi (originalAnchorLaw a))) =
      ∫⁻ p:ℝ×ℝ, ENNReal.ofReal (p.1^2)*((1/2:ℝ≥0∞)*
        (ENNReal.ofReal (812-actualParamMixture (n+1) k 1 sγ sΔ p.1 p.2)+
         ENNReal.ofReal (812-actualParamMixture (n+1) k (-1) sγ sΔ p.1 p.2)))
        ∂actualTKCellMeasure n k := by
  simp_rw [actualDirectionCellCost_integral_product]
  let f:Fin 37→(ℝ×ℝ)→ℝ≥0∞:=fun a p=>ENNReal.ofReal (originalSevenWeight a:ℝ)*
    (ENNReal.ofReal (p.1^2)*((Measure.pi (originalAnchorLaw a))
      (originalPrefixBad37 (n+1) k (sγ*p.1^2) (sΔ*p.1*p.2))))
  have hf:∀a:Fin 37,Measurable (f a):=by
    intro a
    exact measurable_const.mul ((measurable_fst.pow_const _).ennreal_ofReal.mul
      (actualTKCellMass_measurable a n k sγ sΔ))
  have he:∀ a:Fin 37, ENNReal.ofReal (originalSevenWeight a:ℝ)*
     (∫⁻ p:ℝ×ℝ, ENNReal.ofReal (p.1^2)*((Measure.pi (originalAnchorLaw a))
        (originalPrefixBad37 (n+1) k (sγ*p.1^2) (sΔ*p.1*p.2))) ∂actualTKCellMeasure n k) =
        ∫⁻ p, f a p ∂actualTKCellMeasure n k := by
    intro a
    unfold f
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [he]
  rw [←lintegral_finsetSum _ (fun a _=>hf a)]
  apply lintegral_congr
  intro p
  unfold f actualParamMixture
  have hsum : (∑ a:Fin 37,ENNReal.ofReal (originalSevenWeight a:ℝ)*
      (ENNReal.ofReal (p.1^2)*((Measure.pi (originalAnchorLaw a))
       (originalPrefixBad37 (n+1) k (sγ*p.1^2) (sΔ*p.1*p.2))))) =
      ENNReal.ofReal (p.1^2)*(∑ a:Fin 37,ENNReal.ofReal (originalSevenWeight a:ℝ)*
        ((Measure.pi (originalAnchorLaw a)) (originalPrefixBad37 (n+1) k (sγ*p.1^2) (sΔ*p.1*p.2)))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ac_rfl
  rw [hsum,originalAnchorFailure_weighted_ennreal]

#print axioms actualTKCellMass_measurable
#print axioms actualWeightedDirectionCell_integral
end
end ChapterSixVolume
