import ParityChartWeightedBand
import ParityChartLocalNegative
/-! # Right-hand localized term of §5 (11), in the actual Borel entry chart. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter
open scoped Topology ENNReal
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.ParityGaussian

def upperRatio (C : ℝ) (_ r : ℝ) := 1+C*r

theorem upperRatio_area {μ : Measure ℝ} {R C : ℝ} (hC : 0 ≤ C) :
    AreaBound μ R C (upperRatio C) := by
  intro r hr
  exact Eventually.of_forall fun _ => by
    rw [upperRatio,show 1+C*r-1 = C*r by ring,abs_of_nonneg (mul_nonneg hC hr.1.le)]

theorem upper_profile_of_C3 {ν : Measure ℝ} {p : ℝ→ℝ} (hp : Measurable p)
    [IsFiniteMeasure (baseMeasure ν p)]
    {η d δ R C : ℝ} (hη : 0 < η) (hd : 0 < d) (hd' : d < 1/2) (hR : 0 < R) (hC : 0 ≤ C)
    (hI : ∀ᵐ s ∂baseMeasure ν p, Qlo ≤ qRay s ∧ qRay s ≤ Qhi)
    (b : OrthonormalBasis (Fin 3) ℝ E3)
    (hC3 : ∀ r ∈ Ioo 0 R, ∃ pᵣ : ℝ → ℝ,
      Measure.map (fun z => terminalCoord η b (r,z)) (volume.restrict (fiber (entryCoords η δ R b) r)) =
        ν.withDensity (fun s => ENNReal.ofReal (pᵣ s)) ∧
      ∀ᵐ s ∂ν, 0 ≤ p s ∧ 0 ≤ pᵣ s ∧ |pᵣ s-p s| ≤ C*r*p s)
    {β : ℝ} (hβ : 0 < β) :
    (∫⁻ x in entryCoords η δ R b, ENNReal.ofReal (chartConstant η*x.1^2) *
        ENNReal.ofReal (negProfile η d β (terminalCoord η b) x)) ≤
      ENNReal.ofReal (sectionIntegral (baseMeasure ν p) (tRay η) (Aneg d qRay)
        (fun s => jacNeg d (qRay s)) (upperRatio C) β R (chartConstant η)) := by
  let μ := baseMeasure ν p
  let K := upperRatio C
  let w := fun s => jacNeg d (qRay s)
  let W := fun z => ENNReal.ofReal (weightedBand β (chartConstant η) (tRay η) (Aneg d qRay) w z)
  have hCstar := (chartConstant_pos hη).le
  have hW : Measurable W := by unfold W weightedBand tRay Aneg bandNeg w jacNeg qRay ParityGaussian.D;fun_prop
  have hwm : Measurable w := by unfold w jacNeg qRay;fun_prop
  have hm : 0 < negMin d := by
    unfold negMin
    have h : 0 < 1-d := by linarith only [hd']
    positivity
  have hA : Measurable (Aneg d qRay) := by unfold Aneg bandNeg qRay ParityGaussian.D;fun_prop
  have hK : Measurable (fun z : ℝ × ℝ => K z.1 z.2) := by unfold K upperRatio;fun_prop
  have hw : ∀ᵐ s ∂μ, 0 ≤ w s ∧ w s ≤ jacNeg d Qlo := by
    filter_upwards [hI] with s hs
    have hd0 : 0 < 1-d := by linarith only [hd']
    unfold w jacNeg
    exact ⟨(one_div_pos.mpr (mul_pos hd0 (qBounds.1.trans_le hs.1))).le,
      one_div_le_one_div_of_le (mul_pos hd0 qBounds.1) (mul_le_mul_of_nonneg_left hs.1 hd0.le)⟩
  have hk0 (r : ℝ) (hr : r ∈ Ioo 0 R) : ∀ᵐ s ∂μ, 0 ≤ K s r :=
    Eventually.of_forall fun _ => add_nonneg zero_le_one (mul_nonneg hC hr.1.le)
  have hpref (x : Box) :
      ENNReal.ofReal (chartConstant η*x.1^2) * ENNReal.ofReal (negProfile η d β (terminalCoord η b) x) =
        W (x.1,terminalCoord η b x) := by
    rw [←ENNReal.ofReal_mul (mul_nonneg hCstar (sq_nonneg _))]
    unfold W negProfile weightedBand
    congr 1
    ring
  simp only [hpref]
  rw [polar_sections (entryCoords_m η δ R b) (fun _ hx => entryCoords_band hx)
    (terminalCoord_m η b) (m:=fun r => Measure.map (fun z => terminalCoord η b (r,z))
      (volume.restrict (fiber (entryCoords η δ R b) r))) (fun _ _ => rfl) hW]
  rw [weighted_sections_lintegral (μ:=μ) hβ hCstar hR hC hm (tRay_m η) hA hwm
    (Eventually.of_forall fun s => div_nonneg (mul_nonneg (sq_nonneg s) constants.2.1.le) hη.le)
    (hI.mono fun _ h => neg_min hd hd' (qBounds.1.trans_le h.1) (h.2.trans_lt qBounds.2.2))
    hw hK (upperRatio_area hC) hk0]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  obtain ⟨pᵣ,hmap,ha⟩ := hC3 r hr
  rw [hmap]
  have hμ : ν.withDensity (fun s => ENNReal.ofReal (pᵣ s)) ≤
      μ.withDensity (fun s => ENNReal.ofReal (K s r)) := by
    let f := fun s => ENNReal.ofReal (p s)
    let g := fun _ : ℝ => ENNReal.ofReal (1+C*r)
    change _ ≤ (ν.withDensity f).withDensity g
    have hf : Measurable f := ENNReal.measurable_ofReal.comp hp
    rw [←withDensity_mul ν hf (measurable_const : Measurable g)]
    apply withDensity_mono
    filter_upwards [ha] with s hs
    change ENNReal.ofReal (pᵣ s) ≤ ENNReal.ofReal (p s)*ENNReal.ofReal (1+C*r)
    rw [←ENNReal.ofReal_mul hs.1]
    exact ENNReal.ofReal_le_ofReal (by linarith only [(abs_le.mp hs.2.2).2])
  exact lintegral_mono' hμ le_rfl

#print axioms upper_profile_of_C3


end MAIS.CoinLine.ParityChart
