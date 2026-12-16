import ParityValAssembly
import ParityHistMetric

noncomputable section
namespace MAIS.CoinLine.ParityChart.CompactC3
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.ParityChart MAIS.CoinLine.Parity.History
attribute [local irreducible] pattern live
set_option maxRecDepth 4096

/-! A physical chart without the separate paper-specific Entry cutoff. -/
structure Data (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (X s₀ s₁ ρ : ℝ) where
  D : Dynamics (OpenMasks b)
  C : ℝ
  κ : ℝ
  cone : Cone D
  good : Local D
  ctrl : InverseControl D C κ
  guardData : ActualGuardSlab η b D openChoice
  hrho : D.ρ=ρ
  hk : 0≤D.k
  hBox : D.box=closedBall (0:Plane) X
  hSpan : D.span=Icc s₀ s₁
  hPlane : ∀ a, D.F a=pairPlane η b (openChoice a)
  hDeriv : ∀ a, cone.P a=fderiv ℝ (orthoPair η b (openChoice a))

theorem data_of_interval {b : OrthonormalBasis (Fin 3) ℝ E3}
    (hb : b 0=unitAxis) {s₀ s₁ Xmin : ℝ} (hs₀ : 0<s₀) (hspan : s₀≤s₁)
    (hq : ∀ s ∈ Icc s₀ s₁, 0<qRay s ∧ qRay s<1) :
    ∃ X ρ : ℝ, Xmin≤X ∧ 0≤ρ ∧ ρ<1 ∧
      ∀ᶠ η in 𝓝 (0:ℝ), 0<η → ∀ Rmax>0,
        ∃ B : Data η b X s₀ s₁ ρ, B.D.R≤Rmax := by
  obtain ⟨X,ρ,hX,hρ,hρ',h⟩ := original_cone_with_true_guards (b:=b)
    (Xmin:=Xmin) (mask:=openChoice (b:=b)) hb hs₀ hspan hq
  refine ⟨X,ρ,hX,hρ,hρ',?_⟩
  filter_upwards [h] with η hη he R hm
  obtain ⟨D,C,κ,G,L,I,A,hR,hDρ,hθ,hk,hB,hS,hr,hd,hF,hDeriv⟩ := hη he R hm
  exact ⟨⟨D,C,κ,G,L,I,A,hDρ,hk,hB,hS,hF,hDeriv⟩,hR⟩

theorem enlarged_terminal_interval {lo hi : ℝ} (hlo : 0<lo) (hOrd : lo≤hi)
    (hq : ∀ s∈Icc lo hi, 0<qRay s ∧ qRay s<1) :
    ∃ m>0, m<lo ∧ ∀ s ∈ Icc (lo-m) (hi+m), 0<qRay s ∧ qRay s<1 := by
  have hc : Continuous qRay := by unfold qRay;fun_prop
  have hl : ∀ᶠ t in 𝓝 lo, 0<qRay t :=
    tendsto_const_nhds.eventually_lt (hc.tendsto lo) (hq lo ⟨le_rfl,hOrd⟩).1
  have hh : ∀ᶠ t in 𝓝 hi, qRay t<1 :=
    (hc.tendsto hi).eventually_lt tendsto_const_nhds (hq hi ⟨hOrd,le_rfl⟩).2
  obtain ⟨a,ha,ha'⟩ := Metric.eventually_nhds_iff.mp hl
  obtain ⟨b,hb,hb'⟩ := Metric.eventually_nhds_iff.mp hh
  let m := min (lo/2) (min (a/2) (b/2))
  have hm : 0<m := lt_min (div_pos hlo (by norm_num)) (lt_min (by positivity) (by positivity))
  have hm₀ : m<lo := (min_le_left _ _).trans_lt (by linarith [hlo])
  have hma : m<a := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hmb : m<b := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hL : 0<qRay (lo-m) := ha' (by
    rw [Real.dist_eq,show lo-m-lo= -m by ring,abs_neg,abs_of_pos hm]; exact hma)
  have hH : qRay (hi+m)<1 := hb' (by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos hm];exact hmb)
  exact ⟨m,hm,hm₀,fun s hs => ⟨hL.trans_le (qRay_mono_pos (sub_nonneg.mpr hm₀.le) hs.1),
    (qRay_mono_pos ((sub_nonneg.mpr hm₀.le).trans hs.1) hs.2).trans_lt hH⟩⟩

#print axioms data_of_interval
#print axioms enlarged_terminal_interval

end MAIS.CoinLine.ParityChart.CompactC3
end
