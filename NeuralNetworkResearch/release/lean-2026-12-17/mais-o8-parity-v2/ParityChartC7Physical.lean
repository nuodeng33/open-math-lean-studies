import ParityChartC2Base
import ParityChartC2Derivative

/-! # Blocks of the true paired derivative, including amplitude factors. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

theorem physical_pair_derivative {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {m : Choice} {z : Box} (h₁ : rate η b m 1 z ≠ 0)
    (h₂ : rate η b Length827Bridge.full (-1) (orthoStep η b m 1 z) ≠ 0) (v : Box) :
    (fderiv ℝ (orthoPair η b m) z) v =
      (pairRate η b m z*v.1+z.1*(fderiv ℝ (pairRate η b m) z) v,
       v.2.1+2*z.1*v.1*pairLongError η b m z+
        z.1^2*(fderiv ℝ (pairLongError η b m) z) v,
       (fderiv ℝ (pairPlane η b m) z) v) := by
  have hr : HasFDerivAt (fun y : Box => y.1) readProj z := hasFDerivAt_fst
  have hRs := (pairRate_analytic h₁).differentiableAt.hasFDerivAt
  have hBs := (pairLongError_analytic h₁).differentiableAt.hasFDerivAt
  have hXs := (pairPlane_analytic h₁ h₂).differentiableAt.hasFDerivAt
  have hs : HasFDerivAt (fun y : Box => y.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ Plane).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Plane))) z :=
    (hasFDerivAt_snd (𝕜:=ℝ) (p:=z)).fst
  have hD := (hr.fun_mul hRs).prodMk ((hs.add ((hr.pow 2).fun_mul hBs)).prodMk hXs)
  have hΦ := hD.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (pair_normal_form η b m))
  rw [hΦ.fderiv]
  apply Prod.ext
  · simp only [ContinuousLinearMap.prod_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul]
    change z.1 * _ + pairRate η b m z*v.1 = _
    ring
  · apply Prod.ext
    · simp only [ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
      change v.2.1+(z.1^2*(fderiv ℝ (pairLongError η b m) z) v+
        pairLongError η b m z*((2:ℕ) • z.1^1 * v.1)) = _
      norm_num
      ring
    · rfl

#print axioms physical_pair_derivative


end MAIS.CoinLine.ParityChart
