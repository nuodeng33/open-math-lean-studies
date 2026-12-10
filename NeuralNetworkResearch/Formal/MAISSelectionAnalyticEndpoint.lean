import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The analytic zero-endpoint step for quadratic MAIS O5

An analytic tensor curve has either an identically vanishing germ or a
first nonzero coefficient. On the positive side of the origin, division by
the norm removes the positive scalar power in its analytic factorization.
-/

open Filter Set
open scoped Topology

namespace MAIS.SelectionAnalyticEndpoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def normalized (x : E) : E := ‖x‖⁻¹ • x

theorem norm_normalized {x : E} (hx : x ≠ 0) : ‖normalized x‖ = 1 := by
  rw [normalized, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem normalized_smul_of_pos {c : ℝ} (hc : 0 < c) (x : E) :
    normalized (c • x) = normalized x := by
  simp only [normalized, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

theorem continuousAt_normalized {x : E} (hx : x ≠ 0) : ContinuousAt normalized x :=
  (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id

/-- An analytic curve either vanishes on a neighborhood of zero or has a
nonzero tail and a unit normalized limit on the positive side. -/
theorem eventually_zero_or_tendsto_normalized_right {f : ℝ → E}
    (hf : AnalyticAt ℝ f 0) :
    (∀ᶠ s in 𝓝 (0 : ℝ), f s = 0) ∨
      ∃ v, ‖v‖ = 1 ∧ (∀ᶠ s in 𝓝[>] (0 : ℝ), f s ≠ 0) ∧
        Tendsto (fun s => normalized (f s)) (𝓝[>] (0 : ℝ)) (𝓝 v) := by
  by_cases hzero : ∀ᶠ s in 𝓝 (0 : ℝ), f s = 0
  · exact Or.inl hzero
  · obtain ⟨n, g, hg, hg0, hfact⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hzero
    have hs : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
    have hg_ne : ∀ᶠ s in 𝓝 (0 : ℝ), g s ≠ 0 :=
      hg.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds (by simpa using hg0))
    have hfact' := hfact.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    refine Or.inr ⟨normalized (g 0), norm_normalized hg0, ?_, ?_⟩
    · filter_upwards [hfact', hg_ne.filter_mono nhdsWithin_le_nhds, hs] with s hfs hgs hpos
      rw [hfs, sub_zero]
      exact smul_ne_zero (pow_pos hpos n).ne' hgs
    · have hG : Tendsto (fun s => normalized (g s)) (𝓝[>] (0 : ℝ)) (𝓝 (normalized (g 0))) :=
        ((continuousAt_normalized hg0).comp hg.continuousAt).continuousWithinAt
      refine hG.congr' ?_
      filter_upwards [hfact', hs] with s hfs hpos
      rw [hfs, sub_zero, normalized_smul_of_pos (pow_pos hpos n)]

noncomputable def decayClock (decay t : ℝ) : ℝ := Real.exp (-(2 * decay) * t)

theorem tendsto_decayClock_right {decay : ℝ} (hdecay : 0 < decay) :
    Tendsto (decayClock decay) atTop (𝓝[>] (0 : ℝ)) :=
  Real.tendsto_exp_atBot_nhdsGT.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))

/-- The zero-germ and finite-order alternatives transfer to real time under
the exponential clock. Any positive scalar factor of the logits cancels. -/
theorem eventually_zero_or_tendsto_normalized_atTop {decay : ℝ} (hdecay : 0 < decay)
    {f tensor : ℝ → E} {scale : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hscale : ∀ᶠ t in atTop, 0 < scale t)
    (htensor : ∀ᶠ t in atTop, tensor t = scale t • f (decayClock decay t)) :
    (∀ᶠ t in atTop, tensor t = 0) ∨
      ∃ v, ‖v‖ = 1 ∧ (∀ᶠ t in atTop, tensor t ≠ 0) ∧
        Tendsto (fun t => normalized (tensor t)) atTop (𝓝 v) := by
  have hclock := tendsto_decayClock_right hdecay
  rcases eventually_zero_or_tendsto_normalized_right hf with hzero | ⟨v, hv, hne, hlim⟩
  · left
    filter_upwards [htensor, hclock.eventually (hzero.filter_mono nhdsWithin_le_nhds)] with t ht hz
    rw [ht, hz, smul_zero]
  · refine Or.inr ⟨v, hv, ?_, ?_⟩
    · filter_upwards [htensor, hscale, hclock.eventually hne] with t ht hp hn
      rw [ht]
      exact smul_ne_zero hp.ne' hn
    · refine (hlim.comp hclock).congr' ?_
      filter_upwards [htensor, hscale] with t ht hpos
      change normalized (f (decayClock decay t)) = normalized (tensor t)
      rw [ht, normalized_smul_of_pos hpos]

/-- A positively cubic tensor map transfers the analytic-germ alternative
from the rescaled parameter path to the physical-time tensor. -/
theorem cubic_tensor_endpoint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {decay : ℝ} (hdecay : 0 < decay) {V : P → E} {θ z : ℝ → P}
    (hV : AnalyticAt ℝ V (z 0)) (hz : AnalyticAt ℝ z 0)
    (hcubic : ∀ (c : ℝ) (x : P), 0 < c → V (c • x) = c ^ 3 • V x)
    (hθ : ∀ᶠ t in atTop, θ t = decayClock decay t • z (decayClock decay t)) :
    (∀ᶠ t in atTop, V (θ t) = 0) ∨
      ∃ v, ‖v‖ = 1 ∧ (∀ᶠ t in atTop, V (θ t) ≠ 0) ∧
        Tendsto (fun t => normalized (V (θ t))) atTop (𝓝 v) := by
  refine eventually_zero_or_tendsto_normalized_atTop hdecay (hV.comp hz)
    (scale := fun t => (decayClock decay t)^3)
    (Eventually.of_forall fun t => pow_pos (Real.exp_pos _) 3) ?_
  filter_upwards [hθ] with t ht
  rw [ht]
  exact hcubic _ _ (Real.exp_pos _)

#print axioms norm_normalized
#print axioms normalized_smul_of_pos
#print axioms continuousAt_normalized
#print axioms eventually_zero_or_tendsto_normalized_right
#print axioms tendsto_decayClock_right
#print axioms eventually_zero_or_tendsto_normalized_atTop
#print axioms cubic_tensor_endpoint

end MAIS.SelectionAnalyticEndpoint
