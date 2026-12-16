import ParityChartLower
/-! # Apply the positive physical inequality without jointly choosing densities. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter
open scoped Topology ENNReal
open MAIS.CoinLine.ParityGaussian MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

def lowerRatio (C : ℝ) (_ r : ℝ) := max 0 (1-C*r)

theorem lowerRatio_area {μ : Measure ℝ} {R C : ℝ} (hC : 0 ≤ C) :
    AreaBound μ R C (lowerRatio C) := by
  intro r hr
  exact Eventually.of_forall fun s => by
    unfold lowerRatio
    have h := mul_nonneg hC hr.1.le
    have hu : max 0 (1-C*r) ≤ 1 := max_le (by norm_num) (by linarith only [h])
    rw [abs_of_nonpos (sub_nonpos.mpr hu)]
    linarith only [le_max_right (0:ℝ) (1-C*r)]

theorem loPhys_of_C3_sections {ν : Measure ℝ} {p : ℝ→ℝ} (hp : Measurable p)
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
    ∀ β > 0, sectionIntegral (baseMeasure ν p) (tRay η) (Apos d qRay) (fun _ => 1)
      (lowerRatio C) β R (chartConstant η) ≤ mass (plus η) β := by
  refine loPhys_of_dominated_sections hη hd hR hC hI ?_ (lowerRatio_area hC) ?_ b hEm hE hτ ?_ hlocal
  · unfold lowerRatio;fun_prop
  · intro r hr
    exact Eventually.of_forall fun s => le_max_left _ _
  · intro r hr
    obtain ⟨pᵣ,hm,ha⟩ := hC3 r hr
    rw [hm,baseMeasure]
    let f := fun s => ENNReal.ofReal (p s)
    let k := fun s => ENNReal.ofReal (lowerRatio C s r)
    change (ν.withDensity f).withDensity k ≤ _
    have hf : Measurable f := ENNReal.measurable_ofReal.comp hp
    have hk : Measurable k := by change Measurable (fun _ : ℝ => ENNReal.ofReal (max 0 (1-C*r))); exact measurable_const
    rw [←withDensity_mul ν hf hk]
    apply withDensity_mono
    filter_upwards [ha] with s hs
    change ENNReal.ofReal (p s)*ENNReal.ofReal (lowerRatio C s r) ≤ ENNReal.ofReal (pᵣ s)
    rw [←ENNReal.ofReal_mul hs.1]
    apply ENNReal.ofReal_le_ofReal
    unfold lowerRatio
    by_cases h : 0 ≤ 1-C*r
    · rw [max_eq_right h]
      linarith only [(abs_le.mp hs.2.2).1]
    · rw [max_eq_left (le_of_not_ge h),mul_zero]
      exact hs.2.1

#print axioms loPhys_of_C3_sections


end MAIS.CoinLine.ParityChart
