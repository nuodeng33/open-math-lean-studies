import ParityGaussianMain
import ParityGaussianPatch
import ParityGaussianDensity

/-! # The exact Gaussian comparison connects to the already checked parity gap rule -/
noncomputable section
namespace MAIS.CoinLine.ParityGaussian
open MeasureTheory Set Real Filter
open scoped Topology ENNReal


variable {μ : Measure ℝ} [IsFiniteMeasure μ] {q t : ℝ→ℝ} {K : ℝ→ℝ→ℝ}

theorem D_upper {q qhi : ℝ} (hq : 0 ≤ q) (h : q ≤ qhi) (hqhi : qhi < 1) :
    D q ≤ 3*(1+qhi)/(1-qhi^2) := by
  have hq' := h.trans_lt hqhi
  have hq0 : 0 < 1-q^2 := by nlinarith only [mul_pos (sub_pos.mpr hq') (show 0<1+q by positivity)]
  have hh0 : 0 < 1-qhi^2 := by
    have hh := hq.trans h
    nlinarith only [mul_pos (sub_pos.mpr hqhi) (show 0<1+qhi by positivity)]
  have hnum : (1+q)*(3-q) ≤ 3*(1+qhi) :=
    by nlinarith only [mul_nonneg (show 0 ≤ 1+q by positivity) hq, h]
  have hden : 1-qhi^2 ≤ 1-q^2 :=
    sub_le_sub_left (pow_le_pow_left₀ hq h 2) _
  unfold D
  exact (div_le_div_of_nonneg_right hnum hq0.le).trans
    (div_le_div_of_nonneg_left (show 0 ≤ 3*(1+qhi) by have := hq.trans h; positivity) hh0 hden)

theorem strict_after_gaussian11 (p : Parameters) {η b c T : ℝ}
    (hBC : b < c) (hgap : cNeg p.d p.qhi < cPos p.d)
    (hq : Measurable q) (ht : Measurable t) (ht' : ∀ᵐ s ∂μ, 0 ≤ t s)
    (hb : ∀ᵐ s ∂μ, p.qlo ≤ q s ∧ q s ≤ p.qhi)
    (hk : Measurable (fun z : ℝ × ℝ => K z.1 z.2)) (ha : AreaBound μ p.R p.C K)
    (hpatch : 0 < μ (patch t b))
    (loPhys : ∀ᶠ β : ℝ in atTop,
      sectionIntegral μ t (Apos p.d q) (fun _ => 1) K β p.R p.Cstar ≤ Parity.mass (Parity.plus η) β)
    (hiPhys : ∀ᶠ β : ℝ in atTop, Parity.mass (Parity.minus η) β ≤
      sectionIntegral μ t (Aneg p.d q) (fun s => jacNeg p.d (q s)) K β p.R p.Cstar + T*exp (-β*c)) :
    ∀ᶠ β : ℝ in atTop, Parity.mass (Parity.minus η) β < Parity.mass (Parity.plus η) β := by
  have h : 0 < p.qhi := by
    by_contra! hn
    have hzero : μ (patch t b) = 0 := by
      have he : ∀ᵐ s ∂μ, s ∉ patch t b := hb.mono fun s hs _ =>
        (p.qlo_pos.not_ge (hs.1.trans (hs.2.trans hn))).elim
      simpa only [not_not,Set.setOf_mem_eq] using ae_iff.mp he
    exact hpatch.ne' hzero
  have hA : Measurable (fun s => D (q s)) := by unfold D;fun_prop
  have hD : ∀ᵐ s ∂μ, 3 ≤ D (q s) ∧ D (q s) ≤ 3*(1+p.qhi)/(1-p.qhi^2) :=
    hb.mono fun _ hs => ⟨D_lower (p.qlo_pos.le.trans hs.1) (hs.2.trans_lt p.qhi_lt),
      D_upper (p.qlo_pos.le.trans hs.1) hs.2 p.qhi_lt⟩
  have hM : 0 < 3*(1+p.qhi)/(1-p.qhi^2) := by
    apply div_pos (by positivity)
    nlinarith only [mul_pos (sub_pos.mpr p.qhi_lt) (show 0<1+p.qhi by positivity)]
  obtain ⟨V,hV,hV'⟩ := patch_integral ht hA ht' (by norm_num : (0:ℝ)<3) hM hD p.Cstar_pos hpatch
  have hg := gaussian11 p hq ht ht' hb hk ha loPhys hiPhys
  exact Parity.gap_from_comparison hgap hBC hV (error_limit p)
    ((eventually_gt_atTop (0:ℝ)).mono hV') (hg.mono fun _ h => h.1) (hg.mono fun _ h => h.2)

#print axioms strict_after_gaussian11


end MAIS.CoinLine.ParityGaussian
