import ParityGaussianComparison
/-! # Relation of the computed Gaussian inequalities to (11) and the physical parity events -/
noncomputable section
namespace MAIS.CoinLine.ParityGaussian
open MeasureTheory Set Real Filter
open scoped Topology ENNReal


structure Parameters where
  qlo : ℝ
  qhi : ℝ
  qlo_pos : 0 < qlo
  qhi_lt : qhi < 1
  d : ℝ
  d_pos : 0 < d
  d_lt : d < 1/2
  Cstar : ℝ
  Cstar_pos : 0 < Cstar
  R : ℝ
  R_pos : 0 < R
  C : ℝ
  C_nonneg : 0 ≤ C

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {q t : ℝ→ℝ} {K : ℝ→ℝ→ℝ}

def error (p : Parameters) (β : ℝ) :=
  cPos p.d*err p.C p.R (β*3) + cNeg p.d p.qhi*err p.C p.R (β*negMin p.d)

theorem error_limit (p : Parameters) : Tendsto (error p) atTop (𝓝 0) := by
  have hd : 0 < 1-p.d := by linarith [p.d_lt]
  have hd' : 0 < 1+p.d := by linarith [p.d_pos]
  have hn : 0 < negMin p.d := by unfold negMin;positivity
  have h := ((err_tends (C:=p.C) (by norm_num : 0<(3:ℝ)) p.R_pos).const_mul (cPos p.d)).add
    ((err_tends (C:=p.C) hn p.R_pos).const_mul (cNeg p.d p.qhi))
  simpa only [zero_add,mul_zero,error] using h

theorem gaussian11 (p : Parameters) {η c T : ℝ} (hq : Measurable q) (ht : Measurable t)
    (ht' : ∀ᵐ s ∂μ, 0 ≤ t s) (hb : ∀ᵐ s ∂μ, p.qlo ≤ q s ∧ q s ≤ p.qhi)
    (hk : Measurable (fun z : ℝ × ℝ => K z.1 z.2)) (ha : AreaBound μ p.R p.C K)
    (loPhys : ∀ᶠ β : ℝ in atTop,
      sectionIntegral μ t (Apos p.d q) (fun _ => 1) K β p.R p.Cstar ≤ Parity.mass (Parity.plus η) β)
    (hiPhys : ∀ᶠ β : ℝ in atTop, Parity.mass (Parity.minus η) β ≤
      sectionIntegral μ t (Aneg p.d q) (fun s => jacNeg p.d (q s)) K β p.R p.Cstar + T*exp (-β*c)) :
    ∀ᶠ β : ℝ in atTop,
      (cPos p.d-error p β)*J μ t (fun s => D (q s)) β p.Cstar ≤ Parity.mass (Parity.plus η) β ∧
      Parity.mass (Parity.minus η) β ≤
        (cNeg p.d p.qhi+error p β)*J μ t (fun s => D (q s)) β p.Cstar+T*exp (-β*c) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),loPhys,hiPhys] with β hβ hlo hhi
  have hJ : 0 ≤ J μ t (fun s => D (q s)) β p.Cstar := by
    unfold J
    apply mul_nonneg p.Cstar_pos.le
    apply integral_nonneg_of_ae
    filter_upwards [hb] with s hs
    have hm := D_lower (p.qlo_pos.le.trans hs.1) (hs.2.trans_lt p.qhi_lt)
    have hh := moment_pos (mul_pos hβ ((by norm_num : (0:ℝ)<3).trans_le hm)) 2
    positivity
  have hplus := pos_integral hβ p.R_pos p.C_nonneg p.Cstar_pos.le p.d_pos hq ht ht'
    (hb.mono fun _ h => ⟨p.qlo_pos.trans_le h.1,h.2.trans_lt p.qhi_lt⟩) hk ha
  have hminus := neg_integral hβ p.R_pos p.C_nonneg p.Cstar_pos.le p.d_pos p.d_lt
    p.qlo_pos p.qhi_lt hq ht ht' hb hk ha
  have hd₀ : 0 < 1-p.d := by linarith [p.d_lt]
  have hd₁ : 0 < 1+p.d := by linarith [p.d_pos]
  have hn : 0 < negMin p.d := by unfold negMin;positivity
  have hp' := err_nonneg (R:=p.R) p.C_nonneg (mul_pos hβ (by norm_num : 0<(3:ℝ)))
  have hn' := err_nonneg (R:=p.R) p.C_nonneg (mul_pos hβ hn)
  have hp'' : 0 ≤ cPos p.d := by unfold cPos;positivity
  have hn'' : 0 ≤ cNeg p.d p.qhi := by unfold cNeg;positivity
  unfold error
  constructor
  · linarith only [hlo,hplus,mul_nonneg (mul_nonneg hn'' hn') hJ]
  · linarith only [hhi,hminus,mul_nonneg (mul_nonneg hp'' hp') hJ]

#print axioms error_limit
#print axioms gaussian11


end MAIS.CoinLine.ParityGaussian
