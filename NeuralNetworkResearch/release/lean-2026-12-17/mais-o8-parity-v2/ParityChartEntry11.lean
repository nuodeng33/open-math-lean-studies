import ParityChartNegativeC3
/-! # Actual positive plus and negative entry have the same reference integral J. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter
open scoped Topology ENNReal
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.ParityGaussian

def EntryDensity (η δ R C : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (ν : Measure ℝ) (p : ℝ→ℝ) :=
  ∀ r ∈ Ioo 0 R, ∃ pᵣ : ℝ → ℝ,
      Measure.map (fun z => terminalCoord η b (r,z)) (volume.restrict (fiber (entryCoords η δ R b) r)) =
        ν.withDensity (fun s => ENNReal.ofReal (pᵣ s)) ∧
      ∀ᵐ s ∂ν, 0 ≤ p s ∧ 0 ≤ pᵣ s ∧ |pᵣ s-p s| ≤ C*r*p s

theorem negative_section_nonneg {μ : Measure ℝ} {η d C β R : ℝ}
    (hη : 0 < η) (hd' : d < 1/2) (hC : 0 ≤ C)
    (hI : ∀ᵐ s ∂μ, Qlo ≤ qRay s ∧ qRay s ≤ Qhi) :
    0 ≤ sectionIntegral μ (tRay η) (Aneg d qRay) (fun s => jacNeg d (qRay s))
      (upperRatio C) β R (chartConstant η) := by
  unfold sectionIntegral
  apply mul_nonneg (chartConstant_pos hη).le
  apply integral_nonneg_of_ae
  filter_upwards [hI] with s hs
  have hd0 : 0 < 1-d := by linarith only [hd']
  have hq : 0 < (1-d)*qRay s := mul_pos hd0 (qBounds.1.trans_le hs.1)
  refine mul_nonneg (mul_nonneg (exp_pos _).le (one_div_pos.mpr hq).le) ?_
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact mul_nonneg (add_nonneg zero_le_one (mul_nonneg hC hr.1.le))
    (radial_nonneg _ _ hr.1.le)

theorem two_sided_entry_sections {ν : Measure ℝ} {p : ℝ→ℝ} (hp : Measurable p)
    [IsFiniteMeasure (baseMeasure ν p)]
    {η d δ : ℝ} (hη : 0 < η) (hd : 0 < d) (hd' : d < 1/2) (hg : Guarded η d δ)
    (hI : ∀ᵐ s ∂baseMeasure ν p, Qlo ≤ qRay s ∧ qRay s ≤ Qhi)
    (b : OrthonormalBasis (Fin 3) ℝ E3) :
    ∃ ε > 0, ∀ {R C : ℝ}, 0 < R → 0 ≤ C → EntryDensity η δ R C b ν p →
      ∀ β > 0,
      sectionIntegral (baseMeasure ν p) (tRay η) (Apos d qRay) (fun _ => 1) (lowerRatio C) β R (chartConstant η) ≤
        mass (plus η) β ∧
      mass (NegEntry η δ R ε) β ≤
        sectionIntegral (baseMeasure ν p) (tRay η) (Aneg d qRay) (fun s => jacNeg d (qRay s))
          (upperRatio C) β R (chartConstant η) := by
  obtain ⟨ε,hε,hn⟩ := negative_entry_actual hη hd (by linarith only [hd']) hg
  refine ⟨ε,hε,?_⟩
  intro R C hR hC hc β hβ
  have hq0 : ∀ᵐ s ∂baseMeasure ν p, 0 < qRay s ∧ qRay s < 1 :=
    hI.mono fun _ h => ⟨qBounds.1.trans_le h.1,h.2.trans_lt qBounds.2.2⟩
  refine ⟨loPhys_of_C3_sections hp hη hd hR hC hq0 b (entryCoords_m η δ R b)
    (fun _ hx => entryCoords_band hx) (terminalCoord_m η b) hc (fun _ hx => entryCoords_local hg hx) β hβ,?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (negative_section_nonneg hη hd' hC hI)).mp
  exact (hn R β hβ b).trans (upper_profile_of_C3 hp hη hd hd' hR hC hI b hc hβ)

theorem two_sided_entry11 {ν : Measure ℝ} {p : ℝ→ℝ} (hp : Measurable p)
    [IsFiniteMeasure (baseMeasure ν p)]
    {η d δ : ℝ} (hη : 0 < η) (hd : 0 < d) (hd' : d < 1/2) (hg : Guarded η d δ)
    (hI : ∀ᵐ s ∂baseMeasure ν p, Qlo ≤ qRay s ∧ qRay s ≤ Qhi)
    (b : OrthonormalBasis (Fin 3) ℝ E3) :
    ∃ ε > 0, ∀ {R C : ℝ}, 0 < R → 0 ≤ C → EntryDensity η δ R C b ν p →
      ∀ β > 0,
      ((1-err C R (β*3))*cPos d) *
        J (baseMeasure ν p) (tRay η) (fun s => ParityGaussian.D (qRay s)) β (chartConstant η) ≤ mass (plus η) β ∧
      mass (NegEntry η δ R ε) β ≤
        ((1+err C R (β*negMin d))*cNeg d Qhi) *
          J (baseMeasure ν p) (tRay η) (fun s => ParityGaussian.D (qRay s)) β (chartConstant η) := by
  obtain ⟨ε,hε,hh⟩ := two_sided_entry_sections hp hη hd hd' hg hI b
  refine ⟨ε,hε,?_⟩
  intro R C hR hC hc β hβ
  have hb := hh hR hC hc β hβ
  have h0 : ∀ᵐ s ∂baseMeasure ν p, 0 ≤ tRay η s := Eventually.of_forall fun s =>
    div_nonneg (mul_nonneg (sq_nonneg s) constants.2.1.le) hη.le
  have hq0 : ∀ᵐ s ∂baseMeasure ν p, 0 < qRay s ∧ qRay s < 1 :=
    hI.mono fun _ h => ⟨qBounds.1.trans_le h.1,h.2.trans_lt qBounds.2.2⟩
  have hk0 : Measurable (fun z : ℝ × ℝ => lowerRatio C z.1 z.2) := by unfold lowerRatio;fun_prop
  have hk1 : Measurable (fun z : ℝ × ℝ => upperRatio C z.1 z.2) := by unfold upperRatio;fun_prop
  exact ⟨(pos_integral hβ hR hC (chartConstant_pos hη).le hd qRay_m (tRay_m η)
      h0 hq0 hk0 (lowerRatio_area hC)).trans hb.1,
    hb.2.trans (neg_integral hβ hR hC (chartConstant_pos hη).le hd hd' qBounds.1 qBounds.2.2
      qRay_m (tRay_m η) h0 hI hk1 (upperRatio_area hC))⟩

#print axioms two_sided_entry_sections
#print axioms two_sided_entry11


end MAIS.CoinLine.ParityChart
