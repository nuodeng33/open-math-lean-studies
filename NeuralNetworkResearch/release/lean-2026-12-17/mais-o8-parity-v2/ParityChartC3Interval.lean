import ParityChartC3Cut

/-! # A genuine enlargement of the original terminal interval keeps positive,
subunit curvature. No separate endpoint assumption is needed. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

theorem qRay_sLo : qRay sLo=Qlo := by
  have hk := constants.1
  have hl := qBounds.1
  unfold qRay sLo
  rw [Real.sq_sqrt (by positivity)]
  field_simp [hk.ne']
  <;> ring

theorem qRay_sHi : qRay sHi=Qhi := by
  have hk := constants.1
  have hu := qBounds.2.1
  unfold qRay sHi
  rw [Real.sq_sqrt (by positivity)]
  field_simp [hk.ne']
  <;> ring

theorem sLo_pos : 0<sLo := by unfold sLo; have h := constants.1; have h' := qBounds.1; positivity

theorem sLo_le_sHi : sLo≤sHi := by
  have h : Qlo≤Qhi := by norm_num [Qlo,Qhi]
  apply Real.sqrt_le_sqrt
  exact div_le_div_of_nonneg_right (add_le_add_left h _) constants.1.le

theorem qRay_mono_pos {s t : ℝ} (hs : 0≤s) (ht : s≤t) : qRay s≤qRay t := by
  unfold qRay
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs ht _) constants.1.le) _

theorem enlarged_terminal_interval :
    ∃ m>0, m<sLo ∧ ∀ s ∈ Icc (sLo-m) (sHi+m), 0<qRay s ∧ qRay s<1 := by
  have hc : Continuous qRay := by unfold qRay;fun_prop
  have hl : ∀ᶠ t in 𝓝 sLo, 0<qRay t :=
    tendsto_const_nhds.eventually_lt (hc.tendsto sLo) (by rw [qRay_sLo]; exact qBounds.1)
  have hh : ∀ᶠ t in 𝓝 sHi, qRay t<1 :=
    (hc.tendsto sHi).eventually_lt tendsto_const_nhds (by rw [qRay_sHi]; exact qBounds.2.2)
  obtain ⟨a,ha,ha'⟩ := Metric.eventually_nhds_iff.mp hl
  obtain ⟨b,hb,hb'⟩ := Metric.eventually_nhds_iff.mp hh
  let m := min (sLo/2) (min (a/2) (b/2))
  have hm : 0<m := lt_min (div_pos sLo_pos (by norm_num)) (lt_min (by positivity) (by positivity))
  have hm₀ : m<sLo := (min_le_left _ _).trans_lt (by linarith [sLo_pos])
  have hma : m<a := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hmb : m<b := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hL : 0<qRay (sLo-m) := ha' (by
    rw [Real.dist_eq,show sLo-m-sLo= -m by ring,abs_neg,abs_of_pos hm]; exact hma)
  have hH : qRay (sHi+m)<1 := hb' (by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos hm];exact hmb)
  exact ⟨m,hm,hm₀,fun s hs => ⟨hL.trans_le (qRay_mono_pos (sub_nonneg.mpr hm₀.le) hs.1),
    (qRay_mono_pos ((sub_nonneg.mpr hm₀.le).trans hs.1) hs.2).trans_lt hH⟩⟩

#print axioms enlarged_terminal_interval


end MAIS.CoinLine.ParityChart
