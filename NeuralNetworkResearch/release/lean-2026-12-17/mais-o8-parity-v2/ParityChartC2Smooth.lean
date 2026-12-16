import ParityChartC2Guard
import ParityChartC1Analytic

/-! # Joint analyticity of the actual prescribed paired coordinate maps. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

private theorem sAnalytic (z : Box) : AnalyticAt ℝ (fun y : Box => y.2.1) z :=
  (show AnalyticAt ℝ (fun y : ℝ × Plane => y.1) z.2 from analyticAt_fst).comp
    (show AnalyticAt ℝ (fun y : Box => y.2) z from analyticAt_snd)

private theorem xAnalytic (z : Box) : AnalyticAt ℝ (fun y : Box => y.2.2) z :=
  (show AnalyticAt ℝ (fun y : ℝ × Plane => y.2) z.2 from analyticAt_snd).comp
    (show AnalyticAt ℝ (fun y : Box => y.2) z from analyticAt_snd)

theorem orthoStep_analytic (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : Choice) (σ : ℝ) {z : Box} (hq : rate η b m σ z ≠ 0) :
    AnalyticAt ℝ (orthoStep η b m σ) z := by
  have hr : AnalyticAt ℝ (fun y : Box => y.1) z := analyticAt_fst
  have hρ := chartRate_analytic η b m σ z
  have hg : AnalyticAt ℝ (fun _ : Box => σ • chartGradient η b m) z := analyticAt_const
  have hIn : AnalyticAt ℝ (guardNumerator η b m σ) z := by
    exact ((xAnalytic z).add hg).add (hr.smul (planeError_analytic η b m σ z))
  exact (hr.mul hρ).prod (((sAnalytic z).add ((hr.pow 2).mul
    (longError_analytic η b m σ z))).prod ((hρ.inv hq).smul hIn))

theorem orthoPair_analytic {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {m : Choice} {z : Box} (h₁ : rate η b m 1 z ≠ 0)
    (h₂ : rate η b Length827Bridge.full (-1) (orthoStep η b m 1 z) ≠ 0) :
    AnalyticAt ℝ (orthoPair η b m) z :=
  (orthoStep_analytic η b Length827Bridge.full (-1) h₂).comp (orthoStep_analytic η b m 1 h₁)

theorem pairPlane_analytic {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {m : Choice} {z : Box} (h₁ : rate η b m 1 z ≠ 0)
    (h₂ : rate η b Length827Bridge.full (-1) (orthoStep η b m 1 z) ≠ 0) :
    AnalyticAt ℝ (pairPlane η b m) z :=
  AnalyticAt.comp' (g := fun y : Box => y.2.2) (xAnalytic (orthoPair η b m z))
    (orthoPair_analytic h₁ h₂)

theorem pairRate_analytic {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {m : Choice} {z : Box} (h₁ : rate η b m 1 z ≠ 0) :
    AnalyticAt ℝ (pairRate η b m) z :=
  (chartRate_analytic η b m 1 z).mul (AnalyticAt.comp'
    (g:=rate η b Length827Bridge.full (-1))
    (chartRate_analytic η b Length827Bridge.full (-1) (orthoStep η b m 1 z))
    (orthoStep_analytic η b m 1 h₁))

theorem pairLongError_analytic {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {m : Choice} {z : Box} (h₁ : rate η b m 1 z ≠ 0) :
    AnalyticAt ℝ (pairLongError η b m) z :=
  (longError_analytic η b m 1 z).add (((chartRate_analytic η b m 1 z).pow 2).mul
    (AnalyticAt.comp' (g:=longError η b Length827Bridge.full (-1))
      (longError_analytic η b Length827Bridge.full (-1) (orthoStep η b m 1 z))
      (orthoStep_analytic η b m 1 h₁)))

#print axioms orthoPair_analytic
#print axioms pairPlane_analytic
#print axioms pairRate_analytic
#print axioms pairLongError_analytic


end MAIS.CoinLine.ParityChart
