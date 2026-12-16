import ParityChartPhysical
import ParityChartNegativeImage
import ParityChartNegativeWeight
/-! # One negative update transported into the actual positive survivor chart. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter
open scoped Topology ENNReal
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.ParityGaussian

def unchart (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) : Box → Box :=
  unscale (longScale η) (sideScale η) ∘ (rot b).symm

theorem unchart_m (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) : Measurable (unchart η b) :=
  (unscale_m ..).comp (rot b).symm.measurable

theorem unchart_chart {η : ℝ} (hη : 0 < η) (b : OrthonormalBasis (Fin 3) ℝ E3)
    {x : Box} (hx : x ∈ positive) : unchart η b (chart η b x) = x := by
  unfold unchart chart
  simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  exact inv_scale (long_pos hη) (side_pos hη) hx

def negProfile (η d β : ℝ) (τ : Box → ℝ) (x : Box) :=
  jacNeg d (qRay (τ x)) * exp (-β*(tRay η (τ x)+Aneg d qRay (τ x)*x.1^2))

theorem negProfile_m (η d β : ℝ) {τ : Box → ℝ} (hτ : Measurable τ) :
    Measurable (negProfile η d β τ) := by
  unfold negProfile jacNeg tRay Aneg bandNeg qRay ParityGaussian.D
  fun_prop

theorem image_neg_profile {η d β : ℝ} (hη : 0 < η) (b : OrthonormalBasis (Fin 3) ℝ E3)
    {E : Set Box} (hE : E ⊆ positive) (hEm : MeasurableSet E)
    {τ : Box → ℝ} (hτ : Measurable τ) :
    (∫⁻ y in chart η b '' E, ENNReal.ofReal (negProfile η d β τ (unchart η b y))) =
      ∫⁻ x in E, ENNReal.ofReal (chartConstant η*x.1^2) * ENNReal.ofReal (negProfile η d β τ x) := by
  let W (y : Box) := ENNReal.ofReal (negProfile η d β τ (unchart η b y))
  have hW : Measurable W := ENNReal.measurable_ofReal.comp
    ((negProfile_m η d β hτ).comp (unchart_m η b))
  change (∫⁻ y in ((rot b ∘ scale (longScale η) (sideScale η)) '' E), W y) = _
  rw [rot_scale_jacobian (long_pos hη) (side_pos hη) b hE hEm hW]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hEm] with x hx
  rw [chart_jac]
  change _ * ENNReal.ofReal (negProfile η d β τ (unchart η b (chart η b x))) = _
  rw [unchart_chart hη b (hE hx)]

theorem negative_chart_weight {η d β : ℝ} (hη : 0 < η) (hd : 0 < d) (hd' : d < 1)
    (hβ : 0 < β) (b : OrthonormalBasis (Fin 3) ℝ E3)
    {A : Set State} (hA : MeasurableSet A) {M : Finset Site}
    (hM : ∀ S ∈ A, live L (u S) = M) (hinj : InjOn (Frozen.F η M) A)
    {E : Set Box} (hE : E ⊆ positive) (hEm : MeasurableSet E)
    {τ : Box → ℝ} (hτ : Measurable τ)
    (hs : ∀ S ∈ A, ∃ x ∈ E, unpack (Z η 1 S) = chart η b x ∧
      let q := qRay (τ x)
      0 < q ∧ q < 1 ∧ x.1 ≤ (1+d)*q*|a S| ∧
      (1-d)*ParityGaussian.D q*(a S)^2 ≤ energy (unpack S)-tRay η (τ x) ∧
      (1-d)*q ≤ |(Frozen.D η M S).det|) :
    ENNReal.ofReal (mass A β) ≤
      ∫⁻ x in E, ENNReal.ofReal (chartConstant η*x.1^2) *
        ENNReal.ofReal (negProfile η d β τ x) := by
  rw [←image_neg_profile hη b hE hEm hτ]
  let W (y : Box) := ENNReal.ofReal (negProfile η d β τ (unchart η b y))
  change _ ≤ ∫⁻ y in chart η b '' E, W y
  refine gaussian_negative_image hβ hA hM hinj ?_ ?_
  · intro S hS
    obtain ⟨x,hx,he,_⟩ := hs S hS
    rw [he]
    exact mem_image_of_mem _ hx
  · intro S hS
    obtain ⟨x,hx,he,hq,hq',hr,hEn,hJ⟩ := hs S hS
    rw [he]
    change _ ≤ _ * ENNReal.ofReal (negProfile η d β τ (unchart η b (chart η b x)))
    rw [unchart_chart hη b (hE hx)]
    have hp : 0 < x.1 := hE hx
    have hk := negative_image_gaussian_weight hβ hd hd' hq hq' hp.le (abs_nonneg _)
      hr (by rw [sq_abs]; exact hEn) hJ
    exact hk

#print axioms negative_chart_weight


end MAIS.CoinLine.ParityChart
