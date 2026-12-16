import MAISDecayNoHit
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! The normalized cross-entropy comparison for the original, unrestricted
Clarke dynamics. Both a.e. differentiation and the integral control needed
to pass from local derivatives to finite-time inequalities are proved. -/
namespace MAIS.Decay
noncomputable section
open Filter Topology Set MeasureTheory

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
variable {r : ℝ} {x v : ℝ → Weights ι G}

private def pairing (y : Weights ι G) : Weights ι G →L[ℝ] ℝ where
  toFun x := parameterPair x y
  map_add' x z := by
    simp only [parameterPair,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul, Finset.sum_add_distrib]
    ring
  map_smul' s x := parameterPair_smul s x y
  cont := by unfold parameterPair; fun_prop

theorem IsClarkeFlow.velocity_integrable (h : IsClarkeFlow r x v) {b : ℝ} (hb : 0 ≤ b) :
    IntegrableOn v (Icc 0 b) := by
  unfold IntegrableOn
  simp only [integrable_prod,integrable_pi_iff]
  exact ⟨fun i a => (h.u i a).int b hb,fun i a => (h.w i a).int b hb,fun i a => (h.z i a).int b hb⟩

theorem IsClarkeFlow.delta (h : IsClarkeFlow r x v) {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    x t - x s = ∫ u in Ioc s t, v u := by
  have hv : IntegrableOn v (Ioc s t) := (h.velocity_integrable (hs.trans ht)).mono_set
    (fun _ hu => ⟨hs.trans hu.1.le, hu.2⟩)
  apply parameterPair_ext
  intro y
  change pairing y (x t - x s) = pairing y _
  rw [map_sub, ← (pairing y).integral_comp_comm hv]
  exact (h.pair y).inc s t hs ht

/-- J at positive radius: cross-entropy excess divided by the squared norm. -/
def normalizedCE (z : Weights ι G) :=
  (energy 0 z - Real.log (Fintype.card G)) / sizeSq z

private theorem normalizedCE_with_penalty (r : ℝ) {z : Weights ι G} (hz : 0 < sizeSq z) :
    normalizedCE z = (energy r z - Real.log (Fintype.card G)) / sizeSq z - r := by
  have he : energy r z = energy 0 z + r * sizeSq z := by
    simp [energy,decayObjective,sizeSq]
  unfold normalizedCE
  rw [he]
  field_simp
  ring

open private MAIS.Decay.radialPair_rate from MAISDecayCollapse

variable [Nonempty ι]

private theorem IsClarkeFlow.normalized_ae (h : IsClarkeFlow r x v) (h0 : 0 < sizeSq (x 0))
    (hr : decayThreshold G ≤ r) {b : ℝ} (hb : 0 ≤ b) :
    ∀ᵐ t : ℝ, t ∈ Ioo 0 b → ∃ a ≤ 0, HasDerivAt (normalizedCE ∘ x) a t := by
  have ha := (ae_restrict_iff' measurableSet_Ici).mp h.inclusion
  filter_upwards [ha,h.energy_ae hb] with t ht hd hu
  have hp := h.no_hit h0 t hu.1.le
  obtain ⟨p,hp',he⟩ := ht hu.1.le
  have hrad := clarke_radial_identity r (x t) hp'
  rw [he] at hrad
  have hcs : radialPair r (x t)^2 ≤ sizeSq (v t) * sizeSq (x t) := by
    rw [← hrad,neg_sq]
    exact parameterPair_CS _ _ hp
  have hnn : 0 ≤ radialPair r (x t) :=
    (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hr)) hp.le).trans
      (MAIS.Decay.radialPair_rate _ _)
  have hh := ((hd hu).sub_const (Real.log (Fintype.card G))).div
    (h.squared_deriv hu.1) hp.ne'
  refine ⟨_,?_,(hh.sub_const r).congr_of_eventuallyEq ?_⟩
  · apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    linarith only [hcs,mul_le_mul_of_nonneg_right (radialPair_energy_bound r (x t)) hnn]
  · filter_upwards [Ici_mem_nhds hu.1] with s hs
    exact normalizedCE_with_penalty r (h.no_hit h0 s hs)

/-- Every nonzero trajectory at or above the critical rate is trapped
beneath its initial normalized excess, for every finite nonnegative time. -/
theorem IsClarkeFlow.normalized_bound (h : IsClarkeFlow r x v) (h0 : 0 < sizeSq (x 0))
    (hr : decayThreshold G ≤ r) (b : ℝ) (hb : 0 ≤ b) : normalizedCE (x b) ≤ normalizedCE (x 0) := by
  have hx : ContinuousOn x (Icc 0 b) := h.cont.mono Icc_subset_Ici_self
  have hc : ContinuousOn (normalizedCE ∘ x) (Icc 0 b) :=
    (((energy_charts 0).cont.comp_continuousOn hx).sub continuousOn_const).div
      (sizeSq_continuous.comp_continuousOn hx) (fun t ht => (h.no_hit h0 t ht.1).ne')
  let F := fun (m : BitGate ι G) (z : Weights ι G) =>
    (chartEnergy 0 m z - Real.log (Fintype.card G)) / sizeSq z
  have he (z : Weights ι G) : ∃ m, normalizedCE z = F m z := by
    obtain ⟨m,hm⟩ := (energy_charts 0).cover z
    exact ⟨m,by unfold normalizedCE; rw [hm]⟩
  have hd (m : BitGate ι G) (t) (ht : t ∈ Icc 0 b) : ContDiffAt ℝ 1 (F m) (x t) := by
    apply ContDiffAt.div (((energy_charts 0).smooth m).contDiffAt.sub contDiffAt_const)
    · unfold sizeSq networkSqNorm parameterSqNorm sqNorm; fun_prop
    · exact (h.no_hit h0 t ht.1).ne'
  obtain ⟨K,hK⟩ := compact_chart_control F hx hc hd he
  apply descent_of_ae hb hc ((h.velocity_integrable hb).norm.const_mul (K:ℝ))
    (fun _ => mul_nonneg K.coe_nonneg (norm_nonneg _)) _ (h.normalized_ae h0 hr hb)
  intro t ht
  filter_upwards [hK t ht,self_mem_nhdsWithin] with s hs hu
  refine hs.trans ?_
  have hts : t ≤ s := le_of_lt hu
  rw [h.delta ht.1 hts, intervalIntegral.integral_of_le hts,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) K.coe_nonneg

#print axioms IsClarkeFlow.delta
#print axioms IsClarkeFlow.normalized_bound
end
end MAIS.Decay
