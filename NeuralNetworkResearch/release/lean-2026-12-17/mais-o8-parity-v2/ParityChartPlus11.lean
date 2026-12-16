import ParityChartLowerC3
/-! # Left-hand inequality in Equation (11) on original Gaussian phase events. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter
open scoped Topology ENNReal
open MAIS.CoinLine.ParityGaussian MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

theorem positive11_of_C3_sections {ν : Measure ℝ} {p : ℝ→ℝ} (hp : Measurable p)
    [IsFiniteMeasure (baseMeasure ν p)]
    {η d R C : ℝ} (hη : 0 < η) (hd : 0 < d) (hR : 0 < R) (hC : 0 ≤ C)
    (hI : ∀ᵐ s ∂baseMeasure ν p, 0 < qRay s ∧ qRay s < 1)
    (b : OrthonormalBasis (Fin 3) ℝ E3)
    {E : Set Box} (hEm : MeasurableSet E) (hE : ∀ x ∈ E, x.1 ∈ Ioo 0 R)
    {τ : Box → ℝ} (hτ : Measurable τ)
    (hC3 : ∀ r ∈ Ioo 0 R, ∃ pᵣ : ℝ → ℝ,
      Measure.map (fun z => τ (r,z)) (volume.restrict (fiber E r)) =
        ν.withDensity (fun s => ENNReal.ofReal (pᵣ s)) ∧
      ∀ᵐ s ∂ν, 0 ≤ p s ∧ 0 ≤ pᵣ s ∧ |pᵣ s-p s| ≤ C*r*p s)
    (hlocal : ∀ x ∈ E, 0 < τ x ∧
      VisibleEnd η (initial η b x) (terminal η (τ x)) ∧
      localized d 1 η (fun n => Z η n (initial η b x)) (terminal η (τ x))) :
    ∀ β > 0, ((1-err C R (β*3))*cPos d) *
      J (baseMeasure ν p) (tRay η) (fun s => ParityGaussian.D (qRay s)) β (chartConstant η) ≤
        mass (plus η) β := by
  intro β hβ
  have hq : Measurable qRay := by unfold qRay;fun_prop
  have ht : Measurable (tRay η) := by unfold tRay;fun_prop
  have h0 : ∀ᵐ s ∂baseMeasure ν p, 0 ≤ tRay η s := Eventually.of_forall fun s =>
    div_nonneg (mul_nonneg (sq_nonneg s) constants.2.1.le) hη.le
  have hk : Measurable (fun z : ℝ × ℝ => lowerRatio C z.1 z.2) := by unfold lowerRatio;fun_prop
  exact (pos_integral hβ hR hC (chartConstant_pos hη).le hd hq ht h0 hI hk (lowerRatio_area hC)).trans
    (loPhys_of_C3_sections hp hη hd hR hC hI b hEm hE hτ hC3 hlocal β hβ)

#print axioms positive11_of_C3_sections


end MAIS.CoinLine.ParityChart
