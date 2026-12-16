import ParityLocalInput
import ParityChartEntry11

/-! §5, joint physical endpoint. Only the actual ray classification
and the terminal-coordinate transverse area estimate remain upstream.
This module uses the independently written physical chart and Gaussian
comparison; the area input is deliberately phrased without a lower bound. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open MeasureTheory Real Set Filter
open scoped Topology ENNReal
open MAIS.CoinLine.ParityChart MAIS.CoinLine.ParityGaussian

def EntryArea (η δ : ℝ) : Prop :=
  ∃ (R C : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (ν : Measure ℝ) (p : ℝ → ℝ),
    0 < R ∧ 0 ≤ C ∧ Measurable p ∧ IsFiniteMeasure (baseMeasure ν p) ∧
    (∀ᵐ s ∂baseMeasure ν p, Qlo ≤ qRay s ∧ qRay s ≤ Qhi) ∧
    EntryDensity η δ R C b ν p

def TransverseInput (η : ℝ) : Prop :=
  ∀ D : ℝ, 0 < D → ∃ δ : ℝ, 0 < δ ∧ δ ≤ D ∧ EntryArea η δ

theorem local_of_entry_density {η d δ : ℝ} (he : 0 < η) (hd : 0 < d) (hd' : d < 1/2)
    (hc : cNeg d Qhi < cPos d) (hg : Guarded η d δ) (hδ : 0 < δ)
    (ha : EntryArea η δ) : LocalXI η := by
  obtain ⟨R,C,b,ν,p,hR,hC,hp,hfin,hI,hD⟩ := ha
  letI : IsFiniteMeasure (baseMeasure ν p) := hfin
  obtain ⟨ε,hε,h⟩ := two_sided_entry11 hp he hd hd' hg hI b
  have hi := h hR hC hD
  have hn : 0 < 1-d := by linarith only [hd']
  have hmn : 0 < negMin d := by unfold negMin; positivity
  have hnq := qBounds.2.1
  have hcn : 0 < cNeg d Qhi := by unfold cNeg; positivity
  let W := fun β => ParityGaussian.J (baseMeasure ν p) (tRay η) (fun s => ParityGaussian.D (qRay s)) β
    (chartConstant η)
  let e := fun β => max (err C R (β*3)*cPos d) (err C R (β*negMin d)*cNeg d Qhi)
  have het : Tendsto e atTop (𝓝 0) := by
    have hp₀ := (err_tends (C:=C) (by norm_num : (0:ℝ)<3) hR).mul_const (cPos d)
    have hn₀ := (err_tends (C:=C) hmn hR).mul_const (cNeg d Qhi)
    simpa only [zero_mul,max_self] using hp₀.max hn₀
  refine ⟨d,δ,R,ε,cPos d,cNeg d Qhi,hg,hδ,hR,hε,hcn,hc,W,e,het,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with β hβ
  have hW : 0 ≤ W β := by
    unfold W ParityGaussian.J
    apply mul_nonneg (chartConstant_pos he).le
    apply integral_nonneg_of_ae
    filter_upwards [hI] with s hs
    have hl := ParityGaussian.D_lower (qBounds.1.le.trans hs.1) (hs.2.trans_lt qBounds.2.2)
    have hm := moment_pos (mul_pos hβ ((by norm_num : (0:ℝ)<3).trans_le hl)) 2
    exact mul_nonneg (exp_pos _).le hm.le
  refine ⟨(mul_le_mul_of_nonneg_right ?_ hW).trans (hi β hβ).1,
    (hi β hβ).2.trans (mul_le_mul_of_nonneg_right ?_ hW)⟩
  · have h₁ : err C R (β*3)*cPos d ≤ e β := le_max_left _ _
    linarith only [h₁]
  · have h₂ : err C R (β*negMin d)*cNeg d Qhi ≤ e β := le_max_right _ _
    linarith only [h₂]

theorem local_of_transverse :
    ∀ᶠ η : ℝ in 𝓝 0, 0 < η → TransverseInput η → LocalXI η := by
  obtain ⟨d,hd,hd',hc⟩ := compare_constants qBounds.2.1 qBounds.2.2
  filter_upwards [guarded hd (by linarith)] with η h
  intro he ht
  obtain ⟨D,hD,hg⟩ := h he
  obtain ⟨δ,hδ,hδ',ha⟩ := ht D hD
  have hg' : Guarded η d δ :=
    fun S hs hx => hg S hs (lt_of_lt_of_le (show energy (unpack S)-tRay η (endpoint η S) < δ
      from hx) hδ')
  exact local_of_entry_density he hd hd' hc hg' hδ ha

theorem paper_of_ray_and_transverse
    (hr : ∀ᶠ η : ℝ in 𝓝 0, 0 < η → RayInput η)
    (ht : ∀ᶠ η : ℝ in 𝓝 0, 0 < η → TransverseInput η) : PaperStatement := by
  refine paper_of_local_inputs hr ?_
  filter_upwards [local_of_transverse,ht] with η h hη
  exact fun he => h he (hη he)

end MAIS.CoinLine.Parity.Original
