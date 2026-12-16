import ParityGaussianCoeff
import Mathlib.MeasureTheory.Integral.Prod
/-! # Integrate the relative density comparison against the actual terminal measure
The terminal measure may be p(s)ds restricted to a compact interval; p need not be
continuous nor bounded below. It is deliberately an arbitrary finite measure here. -/
noncomputable section
namespace MAIS.CoinLine.ParityGaussian
open MeasureTheory Set Real Filter
open scoped Topology ENNReal


theorem moment_antitone {b a : ℝ} (ha : 0 < a) (h : a ≤ b) (k : ℕ) :
    moment k b ≤ moment k a := by
  apply integral_mono_ae (integrable_radial (ha.trans_le h) k) (integrable_radial ha k)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  unfold kernel
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (pow_nonneg hr.le k)
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg r)]

def AreaBound (μ : Measure ℝ) (R C : ℝ) (K : ℝ→ℝ→ℝ) : Prop :=
  ∀ r ∈ Ioo (0:ℝ) R, ∀ᵐ s ∂μ, |K s r-1| ≤ C*r

theorem area_reorder {μ : Measure ℝ} [SFinite μ] {R C : ℝ} {K : ℝ→ℝ→ℝ}
    (hk : Measurable (fun z : ℝ × ℝ => K z.1 z.2)) (ha : AreaBound μ R C K) :
    ∀ᵐ s ∂μ, ∀ᵐ r ∂volume.restrict (Ioo (0:ℝ) R), |K s r-1| ≤ C*r := by
  have hmeas : MeasurableSet {z : ℝ × ℝ | |K z.1 z.2-1| ≤ C*z.2} :=
    measurableSet_le (hk.sub measurable_const).abs (measurable_snd.const_mul C)
  apply (Measure.ae_ae_comm hmeas).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact ha r hr

def J (μ : Measure ℝ) (t A : ℝ→ℝ) (β Cstar : ℝ) :=
  Cstar * ∫ s, exp (-β*t s)*moment 2 (β*A s) ∂μ

def sectionIntegral (μ : Measure ℝ) (t A q : ℝ→ℝ) (K : ℝ→ℝ→ℝ) (β R Cstar : ℝ) :=
  Cstar * ∫ s, exp (-β*t s)*q s*reweighted (β*A s) R (K s) ∂μ

theorem radial_measurable {A : ℝ → ℝ} (hA : Measurable A) (β : ℝ) :
    StronglyMeasurable (fun s => moment 2 (β*A s)) := by
  have h : Measurable (fun z : ℝ × ℝ => kernel 2 (β*A z.1) z.2) := by
    unfold kernel;fun_prop
  exact h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioi (0:ℝ)))

theorem reweighted_measurable {A : ℝ → ℝ} {K : ℝ→ℝ→ℝ} (hA : Measurable A)
    (hK : Measurable (fun z : ℝ × ℝ => K z.1 z.2)) (β R : ℝ) :
    StronglyMeasurable (fun s => reweighted (β*A s) R (K s)) := by
  have h : Measurable (fun z : ℝ × ℝ => K z.1 z.2*kernel 2 (β*A z.1) z.2) := by
    unfold kernel;fun_prop
  exact h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioo (0:ℝ) R))

theorem local_uniform {μ : Measure ℝ} [SFinite μ] {A : ℝ→ℝ} {K : ℝ→ℝ→ℝ}
    {β R C m : ℝ} (hβ : 0 < β) (hR : 0 < R) (hC : 0 ≤ C) (hm : 0 < m)
    (hA : ∀ᵐ s ∂μ, m ≤ A s) (hk : Measurable (fun z : ℝ × ℝ => K z.1 z.2))
    (ha : AreaBound μ R C K) :
    ∀ᵐ s ∂μ, |reweighted (β*A s) R (K s)-moment 2 (β*A s)| ≤
      err C R (β*m)*moment 2 (β*A s) := by
  filter_upwards [hA,area_reorder hk ha] with s hs hsa
  have hh : 0 < β*A s := mul_pos hβ (hm.trans_le hs)
  have hks : AEStronglyMeasurable (K s) (volume.restrict (Ioo (0:ℝ) R)) :=
    (hk.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  exact (local_relative hh hR hC hks hsa).trans (mul_le_mul_of_nonneg_right
    (err_antitone hC (mul_pos hβ hm) (mul_le_mul_of_nonneg_left hs hβ.le))
    (moment_pos hh 2).le)

theorem integrable_reference {μ : Measure ℝ} [IsFiniteMeasure μ] {A t : ℝ→ℝ}
    {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (hA : Measurable A) (ht : Measurable t)
    (hA' : ∀ᵐ s ∂μ, m ≤ A s) (ht' : ∀ᵐ s ∂μ, 0 ≤ t s) :
    Integrable (fun s => exp (-β*t s)*moment 2 (β*A s)) μ := by
  apply (integrable_const (moment 2 (β*m))).mono'
    ((by fun_prop : Measurable (fun s => exp (-β*t s))).stronglyMeasurable.mul
      (radial_measurable hA β)).aestronglyMeasurable
  filter_upwards [hA',ht'] with s hs ht
  have hh : 0 < β*A s := mul_pos hβ (hm.trans_le hs)
  change ‖exp (-β*t s)*moment 2 (β*A s)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (exp_pos _).le (moment_pos hh 2).le)]
  exact (mul_le_of_le_one_left (moment_pos hh 2).le
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) ht))).trans
    (moment_antitone (mul_pos hβ hm) (mul_le_mul_of_nonneg_left hs hβ.le) 2)

theorem integrable_section {μ : Measure ℝ} [IsFiniteMeasure μ] {A t q : ℝ→ℝ}
    {K : ℝ→ℝ→ℝ} {β m C R H : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hC : 0 ≤ C) (hR : 0 < R)
    (hA : Measurable A) (ht : Measurable t) (hq : Measurable q)
    (hk : Measurable (fun z : ℝ × ℝ => K z.1 z.2))
    (hA' : ∀ᵐ s ∂μ, m ≤ A s) (ht' : ∀ᵐ s ∂μ, 0 ≤ t s)
    (hq' : ∀ᵐ s ∂μ, |q s| ≤ H) (ha : AreaBound μ R C K) :
    Integrable (fun s => exp (-β*t s)*q s*reweighted (β*A s) R (K s)) μ := by
  apply (integrable_const (H*(1+err C R (β*m))*moment 2 (β*m))).mono'
    (((by fun_prop : Measurable (fun s => exp (-β*t s)*q s)).stronglyMeasurable).mul
      (reweighted_measurable hA hk β R)).aestronglyMeasurable
  filter_upwards [hA',ht',hq',local_uniform hβ hR hC hm hA' hk ha] with s hs ht' hq' he
  have hm' := moment_pos (mul_pos hβ (hm.trans_le hs)) 2
  have hw := moment_antitone (mul_pos hβ hm) (mul_le_mul_of_nonneg_left hs hβ.le) 2
  have hE := err_nonneg (R:=R) hC (mul_pos hβ hm)
  have hH : 0 ≤ H := (abs_nonneg _).trans hq'
  let b := β*A s
  have hloc : |reweighted b R (K s)| ≤ (1+err C R (β*m))*moment 2 (β*m) := by
    have h₁ := abs_sub_abs_le_abs_sub (reweighted b R (K s)) (moment 2 b)
    rw [abs_of_pos hm'] at h₁
    change |reweighted b R (K s)-moment 2 b| ≤ err C R (β*m)*moment 2 b at he
    change moment 2 b ≤ _ at hw
    exact (show |reweighted b R (K s)| ≤ (1+err C R (β*m))*moment 2 b by linarith only [he,h₁]).trans
      (mul_le_mul_of_nonneg_left hw (by linarith only [hE]))
  change ‖exp (-β*t s)*q s*reweighted b R (K s)‖ ≤ _
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (exp_pos _)]
  have ha' : exp (-β*t s) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) ht')
  have he' : exp (-β*t s)*|q s| ≤ H := (mul_le_of_le_one_left (abs_nonneg (q s)) ha').trans hq'
  linarith only [mul_le_mul he' hloc (abs_nonneg _) hH]

#print axioms area_reorder
#print axioms local_uniform
#print axioms integrable_section


end MAIS.CoinLine.ParityGaussian
