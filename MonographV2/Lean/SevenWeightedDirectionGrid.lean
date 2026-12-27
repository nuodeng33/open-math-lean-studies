import SevenWeightedDirectionCell
import SevenSignCellIntegral
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2300000
attribute [local irreducible] actualDirectionCellCost actualSevenFailureUpper actualParamMixture actualQMixture

def actualDirectionGridCost (sγ sΔ:ℝ) (z:Fin 37→ℝ) : ℝ≥0∞ :=
  ∑ n∈Finset.range 24,∑ k∈Finset.range 288,actualDirectionCellCost n k sγ sΔ z

theorem actualDirectionGridCost_measurable (sγ sΔ:ℝ) :
    Measurable (actualDirectionGridCost sγ sΔ) := by
  unfold actualDirectionGridCost
  apply Finset.measurable_sum
  intro n _
  apply Finset.measurable_sum
  intro k _
  exact actualDirectionCellCost_measurable n k sγ sΔ

private theorem actualWeightedDirectionCell_average (n k:ℕ) (sγ sΔ:ℝ) :
    (∑ a:Fin 37,ENNReal.ofReal (originalSevenWeight a:ℝ)*
      (∫⁻ z,actualDirectionCellCost n k sγ sΔ z ∂Measure.pi (originalAnchorLaw a))) =
      (1/2:ℝ≥0∞)*(actualSignCellIntegral n k 1 sγ sΔ+actualSignCellIntegral n k (-1) sγ sΔ) := by
  rw [actualWeightedDirectionCell_integral]
  have h : ∀ p:ℝ×ℝ, ENNReal.ofReal (p.1^2)*((1/2:ℝ≥0∞)*
        (ENNReal.ofReal (812-actualParamMixture (n+1) k 1 sγ sΔ p.1 p.2)+
         ENNReal.ofReal (812-actualParamMixture (n+1) k (-1) sγ sΔ p.1 p.2))) =
      (1/2:ℝ≥0∞)*(ENNReal.ofReal (p.1^2)*ENNReal.ofReal (812-actualParamMixture (n+1) k 1 sγ sΔ p.1 p.2)+
        ENNReal.ofReal (p.1^2)*ENNReal.ofReal (812-actualParamMixture (n+1) k (-1) sγ sΔ p.1 p.2)) := by
    intro p
    rw [mul_left_comm, mul_add (ENNReal.ofReal (p.1^2))]
  simp_rw [h]
  rw [lintegral_const_mul' _ _ (by simp),lintegral_add_left (actualSignCellIntegral_integrand_measurable n k 1 sγ sΔ)]
  rfl

/-- Integrating the actual directional failure costs over all original
anchors and cells yields exactly the two q-sign conditional integrals
at each fixed pair of high signs. -/
theorem actualWeightedDirectionGrid_average (sγ sΔ:ℝ) :
    ENNReal.ofReal (2/820:ℝ)*(∑ a:Fin 37,ENNReal.ofReal (originalSevenWeight a:ℝ)*
      (∫⁻ z,actualDirectionGridCost sγ sΔ z ∂Measure.pi (originalAnchorLaw a))) =
      (1/2:ℝ≥0∞)*(ENNReal.ofReal (actualSevenFailureUpper 1 sγ sΔ)+
        ENNReal.ofReal (actualSevenFailureUpper (-1) sγ sΔ)) := by
  unfold actualDirectionGridCost
  have hN:∀ n:ℕ,Measurable (fun z:Fin 37→ℝ=>∑ k∈Finset.range 288,actualDirectionCellCost n k sγ sΔ z) := by
    intro n
    apply Finset.measurable_sum
    intro k _
    exact actualDirectionCellCost_measurable n k sγ sΔ
  simp_rw [lintegral_finsetSum _ (fun n _=>hN n),
    lintegral_finsetSum _ (fun k _=>actualDirectionCellCost_measurable _ k sγ sΔ)]
  have hdist : ∀ a:Fin 37, ENNReal.ofReal (originalSevenWeight a:ℝ)*
      (∑ n∈Finset.range 24,∑ k∈Finset.range 288,
       ∫⁻ z,actualDirectionCellCost n k sγ sΔ z ∂Measure.pi (originalAnchorLaw a)) =
      ∑ n∈Finset.range 24,∑ k∈Finset.range 288, ENNReal.ofReal (originalSevenWeight a:ℝ)*
        (∫⁻ z,actualDirectionCellCost n k sγ sΔ z ∂Measure.pi (originalAnchorLaw a)) := by
    intro a
    simp only [Finset.mul_sum]
  simp_rw [hdist]
  have hs: (∑ a:Fin 37,∑ n∈Finset.range 24,∑ k∈Finset.range 288,
    ENNReal.ofReal (originalSevenWeight a:ℝ)*
      (∫⁻ z,actualDirectionCellCost n k sγ sΔ z ∂Measure.pi (originalAnchorLaw a))) =
    ∑ n∈Finset.range 24,∑ k∈Finset.range 288,(1/2:ℝ≥0∞)*
      (actualSignCellIntegral n k 1 sγ sΔ+actualSignCellIntegral n k (-1) sγ sΔ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    exact actualWeightedDirectionCell_average n k sγ sΔ
  rw [hs]
  have ht: (∑ n∈Finset.range 24,∑ k∈Finset.range 288,(1/2:ℝ≥0∞)*
      (actualSignCellIntegral n k 1 sγ sΔ+actualSignCellIntegral n k (-1) sγ sΔ)) =
      (1/2:ℝ≥0∞)*((∑ n∈Finset.range 24,∑ k∈Finset.range 288,actualSignCellIntegral n k 1 sγ sΔ)+
       ∑ n∈Finset.range 24,∑ k∈Finset.range 288,actualSignCellIntegral n k (-1) sγ sΔ) := by
    rw [←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [←Finset.sum_add_distrib,Finset.mul_sum]
  rw [ht,mul_left_comm,mul_add,actualSignCellIntegral_total,actualSignCellIntegral_total]

#print axioms actualDirectionGridCost_measurable
#print axioms actualWeightedDirectionGrid_average
end
end ChapterSixVolume
