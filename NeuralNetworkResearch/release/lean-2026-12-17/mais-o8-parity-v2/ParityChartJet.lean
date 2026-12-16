import ParityChartActualStrips
import ParityTransition
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Smooth doubled secants for the literal logistic chart.
No division by the initial amplitude appears in these extensions. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

theorem decay_analytic (t : ℝ) : AnalyticAt ℝ decay t := by
  unfold decay
  exact analyticAt_const.div (analyticAt_const.add (analyticAt_rexp (x:=t))) (by
    have h := Real.exp_pos t
    dsimp
    linarith)

theorem bend_analytic (t : ℝ) : AnalyticAt ℝ bend t := by
  rcases eq_or_ne t 0 with rfl|hn
  · obtain ⟨p,hp⟩ := decay_analytic 0
    exact (show AnalyticAt ℝ (dslope decay 0) 0 from
      ⟨p.fslope,hp.has_fpower_series_dslope_fslope⟩).neg
  · have h₀ : AnalyticAt ℝ (fun x : ℝ => (decay 0-decay x)/x) t :=
      (analyticAt_const.sub (decay_analytic t)).div analyticAt_id hn
    apply (analyticAt_congr ?_).2 h₀
    filter_upwards [(continuousAt_id (x:=t)).eventually_ne hn] with x hx
    change x ≠ 0 at hx
    have h1 := bend_eq x
    rw [one_div] at h1
    rw [show decay 0 = 2⁻¹ by norm_num [decay],eq_div_iff hx]
    linarith [h1]

def bendJet (t : ℝ) := dslope bend 0 t

theorem bendJet_eq (t : ℝ) : t*bendJet t = bend t-1/4 := by
  simpa only [sub_zero,smul_eq_mul,bend_at_zero,bendJet] using
    (sub_smul_dslope bend 0 t)

theorem bendJet_analytic (t : ℝ) : AnalyticAt ℝ bendJet t := by
  rcases eq_or_ne t 0 with rfl|hn
  · obtain ⟨p,hp⟩ := bend_analytic 0
    exact ⟨p.fslope,hp.has_fpower_series_dslope_fslope⟩
  · have h₀ : AnalyticAt ℝ (fun x : ℝ => (bend x-1/4)/x) t :=
      ((bend_analytic t).sub analyticAt_const).div analyticAt_id hn
    apply (analyticAt_congr ?_).2 h₀
    filter_upwards [(continuousAt_id (x:=t)).eventually_ne hn] with x hx
    change x ≠ 0 at hx
    rw [eq_div_iff hx,mul_comm]
    exact bendJet_eq x

#print axioms bendJet_analytic


end MAIS.CoinLine.ParityChart
