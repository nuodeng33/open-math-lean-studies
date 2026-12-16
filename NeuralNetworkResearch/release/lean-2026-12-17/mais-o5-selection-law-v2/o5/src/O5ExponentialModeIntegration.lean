import Batteries.Tactic.OpenPrivate
import O5ExponentialRadialError
import O5ExponentialRadialAmplitude
import MAISSelectionAngularLength
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Integration lemmas shared by angular and radial parts of the actual
finite-fan mode proof. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped Topology Interval NNReal
open private MAIS.SelectionAngularLength.integrableOn_Ioi_of_bounded_norm from MAISSelectionAngularLength
namespace MAIS.O5ExponentialAngular
noncomputable section

theorem positive_gap_on_tail_of_strict_descent {s s' : ℝ → ℝ} {T : ℝ}
    (hLip : LocallyLipschitzOn (Ici T) s)
    (hs : ∀ t ≥ T, 0 ≤ s t)
    (hd : ∀ᵐ t : ℝ, T < t → HasDerivAt s (s' t) t ∧ s' t < 0) :
    ∀ t ≥ T, 0 < s t := by
  have hm := MAIS.SelectionExponentialEnvelope.antitoneOn_of_ae_hasDerivAt_nonpos hLip
    (hd.mono fun _ h ht => ⟨(h ht).1,(h ht).2.le⟩)
  intro t ht
  by_contra! hp
  have hzero (v : ℝ) (hv : t ≤ v) : s v = 0 :=
    le_antisymm ((hm ht (ht.trans hv) hv).trans hp) (hs v (ht.trans hv))
  haveI : (ae (volume.restrict (Ioi t))).NeBot := ae_restrict_neBot.mpr (by rw [Real.volume_Ioi]; exact ENNReal.top_ne_zero)
  have hhit : ∀ᵐ τ ∂volume.restrict (Ioi t), t < τ ∧
      HasDerivAt s (s' τ) τ ∧ s' τ < 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae hd] with τ hτ hτ'
    exact ⟨hτ,hτ' (ht.trans_lt hτ)⟩
  obtain ⟨τ,hτ,ha,hneg⟩ := hhit.exists
  have hEq : s =ᶠ[𝓝 τ] fun _ => (0:ℝ) := by
    filter_upwards [Ioi_mem_nhds hτ] with z hz
    exact hzero z hz.le
  have hConst := (hasDerivAt_const τ (0:ℝ)).congr_of_eventuallyEq hEq
  have hz := ha.unique hConst
  linarith only [hneg,hz]

theorem finite_squared_speed_of_gap {H Hdot D z : ℝ → ℝ} {T : ℝ}
    (hn : ∀ t ≥ T, 0 ≤ H t)
    (hL : ∀ b ≥ T, ∃ K : ℝ≥0, LipschitzOnWith K H (Icc T b))
    (hD : Measurable D) (hz : Measurable z)
    (hd : ∀ᵐ t : ℝ, T < t → HasDerivAt H (Hdot t) t ∧
      (D t)^2/2+(z t)^2 ≤ -Hdot t) :
    IntegrableOn (fun t => (D t)^2+(z t)^2) (Ioi T) volume := by
  let w (t : ℝ) := (D t)^2+(z t)^2
  have hwm : Measurable w := (hD.pow_const 2).add (hz.pow_const 2)
  refine MAIS.SelectionAngularLength.integrableOn_Ioi_of_bounded_norm hwm (M := 2*H T) (fun b hb => ?_)
  obtain ⟨K,hLb⟩ := hL b hb
  have hbase := MAIS.SelectionSlowTime.integral_eq_sub_of_lipschitzOn hb hLb
    (hd.mono fun _ ht hm => (ht hm.1).1)
  have hDom : w ≤ᵐ[volume.restrict (Ioc T b)] fun t => -2*Hdot t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hd] with t ht h
    change w t ≤ -2*Hdot t
    unfold w
    nlinarith only [(h ht.1).2,sq_nonneg (z t)]
  have hDomN : ∀ᵐ t ∂volume.restrict (Ioc T b), ‖w t‖ ≤ -2*Hdot t := by
    filter_upwards [hDom] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold w; positivity)]
    exact ht
  have hwi : IntegrableOn w (Ioc T b) volume :=
    (hbase.1.1.const_mul (-2)).mono' hwm.aestronglyMeasurable hDomN
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr hwi,?_⟩
  simp only [intervalIntegral.integral_of_le hb]
  have hcmp := integral_mono_ae hwi.norm (hbase.1.1.const_mul (-2)) hDomN
  have heq := hbase.2
  rw [intervalIntegral.integral_of_le hb] at heq
  rw [integral_const_mul,heq] at hcmp
  exact hcmp.trans (by linarith only [hn b hb])

#print axioms positive_gap_on_tail_of_strict_descent
#print axioms finite_squared_speed_of_gap
end
end MAIS.O5ExponentialAngular
