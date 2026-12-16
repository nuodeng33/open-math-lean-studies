import ParityChartSections
/-! # The genuine positive probability (11) from the Appendix C.3 section geometry -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter
open scoped Topology ENNReal
open MAIS.CoinLine.ParityGaussian MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

def initial (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (x : Box) :=
  unpack.symm (chart η b x)

theorem initial_amp (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (x : Box) :
    a (initial η b x) = x.1 := rfl

theorem loPhys_of_dominated_sections {μ : Measure ℝ} [IsFiniteMeasure μ]
    {η d R C : ℝ} (hη : 0 < η) (hd : 0 < d) (hR : 0 < R) (hC : 0 ≤ C)
    (hI : ∀ᵐ s ∂μ, 0 < qRay s ∧ qRay s < 1)
    {K : ℝ→ℝ→ℝ} (hk : Measurable (fun z : ℝ × ℝ => K z.1 z.2)) (ha : AreaBound μ R C K)
    (hk0 : ∀ r ∈ Ioo 0 R, ∀ᵐ s ∂μ, 0 ≤ K s r)
    (b : OrthonormalBasis (Fin 3) ℝ E3)
    {E : Set Box} (hEm : MeasurableSet E) (hE : ∀ x ∈ E, x.1 ∈ Ioo 0 R)
    {τ : Box → ℝ} (hτ : Measurable τ)
    (hmap : ∀ r ∈ Ioo 0 R,
      μ.withDensity (fun s => ENNReal.ofReal (K s r)) ≤
        Measure.map (fun z => τ (r,z)) (volume.restrict (fiber E r)))
    (hlocal : ∀ x ∈ E, 0 < τ x ∧
      VisibleEnd η (initial η b x) (terminal η (τ x)) ∧
      localized d 1 η (fun n => Z η n (initial η b x)) (terminal η (τ x))) :
    ∀ β > 0, sectionIntegral μ (tRay η) (Apos d qRay) (fun _ => 1)
      K β R (chartConstant η) ≤ mass (plus η) β := by
  intro β hβ
  let S := unpack.symm '' (chart η b '' E)
  have hP : E ⊆ positive := fun x hx => (hE x hx).1
  have hS : S ⊆ plus η := by
    rintro _ ⟨y,⟨x,hx,rfl⟩,rfl⟩
    exact (local_sign (hlocal x hx).2.1 (hlocal x hx).2.2.1).1.mpr
      (by rw [initial_amp η b x]; exact hP hx)
  have hmass : 0 ≤ mass (plus η) β := integral_nonneg fun _ => (exp_pos _).le
  apply (ENNReal.ofReal_le_ofReal_iff hmass).mp
  rw [sections_lintegral hβ hη hd hR hC hI hk ha hk0]
  calc
    _ ≤ ∫⁻ x in E, ENNReal.ofReal (positiveWeight β η d (x.1,τ x)) := by
      have hw : Measurable (fun z => ENNReal.ofReal (positiveWeight β η d z)) :=
        ENNReal.measurable_ofReal.comp (positiveWeight_m β η d)
      rw [polar_sections hEm hE hτ (m:=fun r => Measure.map (fun z => τ (r,z)) (volume.restrict (fiber E r)))
        (fun _ _ => rfl) hw]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact lintegral_mono' (hmap r hr) le_rfl
    _ ≤ ∫⁻ x in E, ENNReal.ofReal (chartConstant η*x.1^2) * G β (chart η b x) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hEm] with x hx
      unfold positiveWeight G
      rw [ENNReal.ofReal_mul (mul_nonneg (chartConstant_pos hη).le (sq_nonneg _))]
      refine mul_le_mul_left' (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)) _
      have hsv := terminal_spec hη (hlocal x hx).1
      have hl := (hlocal x hx).2.2.2.1.2.1
      change energy (chart η b x) - size (terminal η (τ x)) ≤
        (1+d)*Parity.D (limitQ η (terminal η (τ x))-1)*a (initial η b x)^2 at hl
      rw [hsv.2.2.1,hsv.2.2.2.1,initial_amp] at hl
      have hc : energy (chart η b x) ≤ tRay η (τ x)+Apos d qRay (τ x)*x.1^2 := by
        unfold Apos bandPos ParityGaussian.D
        unfold Parity.D at hl
        linarith only [hl]
      exact mul_le_mul_of_nonpos_left hc (neg_nonpos.mpr hβ.le)
    _ = ENNReal.ofReal (mass S β) := (physical_chart_mass hη hβ b hP hEm).symm
    _ ≤ ENNReal.ofReal (mass (plus η) β) := by
      rw [mass,mass,ofReal_integral_eq_lintegral_ofReal (integrable_energy (neg_neg_of_pos hβ)).restrict
        (Eventually.of_forall fun x => (exp_pos _).le),
        ofReal_integral_eq_lintegral_ofReal (integrable_energy (neg_neg_of_pos hβ)).restrict
        (Eventually.of_forall fun x => (exp_pos _).le)]
      exact lintegral_mono_set (preimage_mono hS)

#print axioms loPhys_of_dominated_sections


end MAIS.CoinLine.ParityChart
