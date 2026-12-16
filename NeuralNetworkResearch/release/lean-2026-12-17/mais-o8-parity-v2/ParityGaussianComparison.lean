import ParityGaussianOuter
/-! # Equation (11): the two radial bands with the exact Jacobian weights -/
noncomputable section
namespace MAIS.CoinLine.ParityGaussian
open MeasureTheory Set Real Filter
open scoped Topology ENNReal


variable {μ : Measure ℝ} [IsFiniteMeasure μ] {q t : ℝ → ℝ} {K : ℝ→ℝ→ℝ}
variable {β m C R Cstar d qlo qhi : ℝ}
def Apos (d : ℝ) (q : ℝ → ℝ) := fun s => bandPos d*D (q s)
def Aneg (d : ℝ) (q : ℝ → ℝ) := fun s => bandNeg d (q s)*D (q s)
def negMin (d : ℝ) := (1-d)/(1+d)^2 * 3

theorem pos_min {d q : ℝ} (hd : 0 < d) (hq : 0 ≤ q) (hq' : q < 1) :
    3 ≤ bandPos d * D q := by
  unfold bandPos
  linarith only [D_lower hq hq',mul_nonneg hd.le ((show 0≤(3:ℝ) by norm_num).trans (D_lower hq hq'))]

theorem neg_min {d q : ℝ} (hd : 0 < d) (hd' : d < 1/2) (hq : 0 < q) (hq' : q < 1) :
    negMin d ≤ bandNeg d q * D q := by
  have hdn : 0 < 1-d := by linarith only [hd']
  have hq2 : q^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hq.le hq'.le 2
  have hf : (1-d)/(1+d)^2 ≤ bandNeg d q := by
    unfold bandNeg
    exact div_le_div_of_nonneg_left hdn.le (by positivity)
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hq2 (sq_nonneg (1+d)))
  unfold negMin
  exact mul_le_mul hf (D_lower hq.le hq') (by norm_num) (by unfold bandNeg;positivity)

theorem pos_integral
    (hβ : 0 < β) (hR : 0 < R) (hC : 0 ≤ C) (hCstar : 0 ≤ Cstar) (hd : 0 < d)
    (hq : Measurable q) (ht : Measurable t) (h0 : ∀ᵐ s ∂μ, 0 ≤ t s)
    (hq' : ∀ᵐ s ∂μ, 0 < q s ∧ q s < 1)
    (hk : Measurable (fun z : ℝ × ℝ => K z.1 z.2)) (ha : AreaBound μ R C K) :
    ((1-err C R (β*3))*cPos d)*J μ t (fun s => D (q s)) β Cstar ≤
      sectionIntegral μ t (Apos d q) (fun _ => 1) K β R Cstar := by
  have hD : Measurable (fun s => D (q s)) := by unfold D;fun_prop
  have hAp : Measurable (Apos d q) := by unfold Apos;fun_prop
  have hAp' : ∀ᵐ s ∂μ, 3 ≤ Apos d q s :=
    hq'.mono fun s h => pos_min hd h.1.le h.2
  have hD' : ∀ᵐ s ∂μ, 3 ≤ D (q s) := hq'.mono fun s h => D_lower h.1.le h.2
  have hf := integrable_reference hβ (by norm_num : 0<(3:ℝ)) hD ht hD' h0
  have hg := integrable_section hβ (by norm_num : 0<(3:ℝ)) hC hR hAp ht
    (measurable_const (a:=(1:ℝ))) hk hAp' h0 (Filter.Eventually.of_forall (fun s : ℝ =>
        le_of_eq (show |(1:ℝ)| = 1 by norm_num))) ha
  have hE := local_uniform hβ hR hC (by norm_num : 0<(3:ℝ)) hAp' hk ha
  let e := err C R (β*3)
  let η := (1-e)*cPos d
  have h_int : (∫ s, η * (exp (-β*t s)*moment 2 (β*D (q s))) ∂μ) ≤
      ∫ s, exp (-β*t s)*1*reweighted (β*Apos d q s) R (K s) ∂μ := by
    apply integral_mono_ae (hf.const_mul η) hg
    filter_upwards [hq',hE] with s hs he
    have hM : moment 2 (β*Apos d q s) = cPos d*moment 2 (β*D (q s)) := by
      rw [Apos,mul_left_comm]
      exact coeff_pos hd (mul_pos hβ ((by norm_num : (0:ℝ)<3).trans_le (D_lower hs.1.le hs.2)))
    have hl : (1-e)*moment 2 (β*Apos d q s) ≤ reweighted (β*Apos d q s) R (K s) := by
      change |reweighted (β*Apos d q s) R (K s)-moment 2 (β*Apos d q s)| ≤
        e*moment 2 (β*Apos d q s) at he
      linarith only [(abs_le.mp he).1]
    rw [hM] at hl
    linarith only [mul_le_mul_of_nonneg_left hl (exp_pos (-β*t s)).le]
  rw [integral_const_mul] at h_int
  unfold J sectionIntegral
  linarith only [mul_le_mul_of_nonneg_left h_int hCstar]

theorem neg_integral
    (hβ : 0 < β) (hR : 0 < R) (hC : 0 ≤ C) (hCstar : 0 ≤ Cstar) (hd : 0 < d) (hd' : d < 1/2)
    (hlo : 0 < qlo) (hhi : qhi < 1)
    (hq : Measurable q) (ht : Measurable t) (ht' : ∀ᵐ s ∂μ, 0 ≤ t s)
    (hq' : ∀ᵐ s ∂μ, qlo ≤ q s ∧ q s ≤ qhi)
    (hk : Measurable (fun z : ℝ × ℝ => K z.1 z.2)) (ha : AreaBound μ R C K) :
    sectionIntegral μ t (Aneg d q) (fun s => jacNeg d (q s)) K β R Cstar ≤
      ((1+err C R (β*negMin d))*cNeg d qhi)*J μ t (fun s => D (q s)) β Cstar := by
  have hD : Measurable (fun s => D (q s)) := by unfold D;fun_prop
  have hAn : Measurable (Aneg d q) := by unfold Aneg bandNeg;fun_prop
  have hJ : Measurable (fun s => jacNeg d (q s)) := by unfold jacNeg;fun_prop
  have hd0 : 0 < 1-d := by linarith only [hd']
  have hn : 0 < negMin d := by unfold negMin;positivity
  have hAn' : ∀ᵐ s ∂μ, negMin d ≤ Aneg d q s :=
    hq'.mono fun s h => neg_min hd hd' (hlo.trans_le h.1) (h.2.trans_lt hhi)
  have hD' : ∀ᵐ s ∂μ, 3 ≤ D (q s) :=
    hq'.mono fun s h => D_lower (hlo.le.trans h.1) (h.2.trans_lt hhi)
  have hJ' : ∀ᵐ s ∂μ, |jacNeg d (q s)| ≤ jacNeg d qlo := by
    filter_upwards [hq'] with s h
    unfold jacNeg
    rw [abs_of_pos (by have := hlo.trans_le h.1;positivity)]
    exact one_div_le_one_div_of_le (mul_pos hd0 hlo) (mul_le_mul_of_nonneg_left h.1 hd0.le)
  have hf := integrable_reference hβ (by norm_num : 0<(3:ℝ)) hD ht hD' ht'
  have hg := integrable_section hβ hn hC hR hAn ht hJ hk hAn' ht' hJ' ha
  have hE := local_uniform hβ hR hC hn hAn' hk ha
  let e := err C R (β*negMin d)
  let η := (1+e)*cNeg d qhi
  have he : 0 ≤ 1+e := by
    have h := err_nonneg (R:=R) hC (mul_pos hβ hn)
    unfold e
    linarith only [h]
  have h_int : (∫ s, exp (-β*t s)*jacNeg d (q s)*reweighted (β*Aneg d q s) R (K s) ∂μ) ≤
       ∫ s, η*(exp (-β*t s)*moment 2 (β*D (q s))) ∂μ := by
    apply integral_mono_ae hg (hf.const_mul η)
    filter_upwards [hq',hE] with s hs h
    have hm : 0 < β*D (q s) :=
      mul_pos hβ ((by norm_num : (0:ℝ)<3).trans_le (D_lower (hlo.le.trans hs.1) (hs.2.trans_lt hhi)))
    have hM : jacNeg d (q s)*moment 2 (β*Aneg d q s) =
        cNeg d (q s)*moment 2 (β*D (q s)) := by
      rw [Aneg,mul_left_comm β]
      exact coeff_neg hd hd' (hlo.trans_le hs.1) hm
    have hf : reweighted (β*Aneg d q s) R (K s) ≤ (1+e)*moment 2 (β*Aneg d q s) :=
      by linarith only [(abs_le.mp h).2]
    have ha' : 0 ≤ jacNeg d (q s) := by have := hlo.trans_le hs.1;unfold jacNeg;positivity
    have h₁ := mul_le_mul_of_nonneg_left hf ha'
    have h₂ := mul_le_mul_of_nonneg_right (cNeg_mono hd hd' (hlo.le.trans hs.1) hs.2)
      (mul_nonneg he (moment_pos hm 2).le)
    linarith only [mul_le_mul_of_nonneg_left h₁ (exp_pos (-β*t s)).le,
      mul_le_mul_of_nonneg_left h₂ (exp_pos (-β*t s)).le,
      congrArg (fun r => (1+e)*exp (-β*t s)*r) hM]
  rw [integral_const_mul] at h_int
  unfold J sectionIntegral
  linarith only [mul_le_mul_of_nonneg_left h_int hCstar]

#print axioms pos_integral
#print axioms neg_integral


end MAIS.CoinLine.ParityGaussian
