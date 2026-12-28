module

public import StructureCompetition.BinaryForms.Compare

/-! Converting local spectral estimates back to the constrained energy problem. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

variable {d : ℕ} {P Q H : ℝ[X]}

theorem trial_energy (d : ℕ) (P Q H : ℝ[X]) (t : ℝ) :
    energy d (trial P Q H t) = energy d P + 2*t*pair d P Q +
      t^2*(energy d Q+2*pair d P H+2*t*pair d Q H+t^2*energy d H) := by
  rw [trial,energy_step,energy_step,pair_add,pair_scale]
  ring

theorem scaled_trial_continuous (d : ℕ) (P Q H : ℝ[X]) {r : ℝ → ℝ}
    (hr : ContinuousAt r 0) (h₀ : r 0=1) :
    ContinuousAt (fun t => energy d ((r t)⁻¹ • trial P Q H t-P)) 0 := by
  simp only [energy_eq,coeff_sub,smul_eq_C_mul,coeff_C_mul,trial,coeff_add,div_eq_mul_inv]
  fun_prop (disch := exact h₀.trans_ne one_ne_zero)

theorem LocalMaximum.scaled (hm : LocalMaximum d P) (hq : Form d Q) (hh : Form d H)
    {r : ℝ → ℝ} (hr : ContinuousAt r 0) (h₀ : r 0=1)
    (hb : ∀ᶠ t in 𝓝[>] (0:ℝ), spectral d (trial P Q H t) ≤ r t) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), energy d (trial P Q H t) ≤ r t^2*energy d P := by
  obtain ⟨hp,_,δ,hδ,h⟩ := hm
  have hu : ∀ᶠ t in 𝓝 (0:ℝ), 0<r t := hr.eventually (lt_mem_nhds (by rw [h₀];norm_num))
  have hv : ∀ᶠ t in 𝓝 (0:ℝ), energy d ((r t)⁻¹ • trial P Q H t-P)<δ := by
    apply (scaled_trial_continuous d P Q H hr h₀).eventually (gt_mem_nhds _)
    dsimp only
    rw [trial_zero,h₀,inv_one,one_smul,sub_self]
    simpa [energy_eq] using hδ
  filter_upwards [hb,hu.filter_mono nhdsWithin_le_nhds,hv.filter_mono nhdsWithin_le_nhds]
    with t hs ht he
  have hf : Feasible d ((r t)⁻¹ • trial P Q H t) := by
    rw [Feasible,spectral_scale,abs_of_pos (inv_pos.mpr ht),inv_mul_le_iff₀ ht,mul_one]
    exact hs
  have hd := h _ ((trial_form hp hq hh _).scale _) hf he
  rwa [energy_scale,inv_pow,inv_mul_le_iff₀ (sq_pos_of_ne_zero ht.ne')] at hd

theorem small_first_bound (hf : Feasible d P) (h : ∀ s∈contacts d P, traceForm d Q s=0)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), spectral d (trial P Q 0 t)≤1+ε*t := by
  apply compact_bound
  intro s hs
  by_cases e : Active d P s
  · have ht : ∀ᶠ x in 𝓝 s, |traceForm d Q x|<ε :=
      (trace_continuous d Q).abs.continuousAt.eventually
        (gt_mem_nhds (by dsimp only;rw [h s ⟨hs,e⟩,abs_zero];exact he))
    filter_upwards [(continuous_snd.continuousAt (x := ((0:ℝ),s))).eventually ht] with z hz hp
    have eq : trial P Q 0 z.1=P+z.1 • Q := by simp [trial]
    rw [eq,trace_add,trace_scale]
    refine (abs_add_le _ _).trans (add_le_add ((trace_le d P _).trans hf) ?_)
    rw [abs_mul,abs_of_pos hp,mul_comm ε]
    exact mul_le_mul_of_nonneg_left hz.le hp.le
  filter_upwards [inactive_bound hf e Q 0] with z hz hp
  exact (hz hp).trans (le_add_of_nonneg_right (mul_nonneg he.le hp.le))

end
end StructureCompetition.BinaryForms
