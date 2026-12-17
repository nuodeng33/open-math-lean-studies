module

public import MAISO6Loss

@[expose] public section

/-! Exact original error power with no logarithmic loss in either direction.
Any Haar normalization on the physical parameter coordinates is allowed. -/
namespace MAIS.O6
noncomputable section
open MeasureTheory Filter Topology Module Metric Set MAIS.O6Noncancelling
open scoped NNReal ENNReal
variable {p : ℕ} {J : Type} [Fintype J] [NeZero p]

def sublevel (V : Set (Params J p)) (ε : ℝ) := {x ∈ V | loss x < ε}

omit [NeZero p] in
theorem params_haar : (volume : Measure (Params J p)).IsAddHaarMeasure := by
  letI h₁ : (volume : Measure (Lookup p)).IsAddHaarMeasure := isAddHaarMeasure_volume_pi _
  letI h₂ : (volume : Measure (Lookup p × Lookup p)).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure ((volume : Measure (Lookup p)).prod (volume : Measure (Lookup p)))
    exact Measure.prod.instIsAddHaarMeasure _ _
  letI h₃ : (volume : Measure (Lookup p × Lookup p × Lookup p)).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure ((volume : Measure (Lookup p)).prod
      (volume : Measure (Lookup p × Lookup p)))
    exact Measure.prod.instIsAddHaarMeasure _ _
  letI ma : MeasurableAdd (Lookup p × Lookup p × Lookup p) :=
    ⟨fun _ => (continuous_const.add continuous_id).measurable,
      fun _ => (continuous_id.add continuous_const).measurable⟩
  exact Measure.pi.isAddHaarMeasure (fun _j : J =>
    (volume : Measure (Lookup p × Lookup p × Lookup p)))

variable (μ : Measure (Params J p)) [μ.IsAddHaarMeasure]

def unitMultiplicity (w : Params J p) (a : ℝ) :=
  ∃ U ∈ 𝓝 w, ∀ V ∈ 𝓝 w, V ⊆ U →
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      l * ε^a ≤ (μ (sublevel V ε)).toReal ∧ (μ (sublevel V ε)).toReal ≤ u * ε^a

theorem regular_volume {w : Params J p} (heq : output w = target)
    (hs : Function.Surjective (fderiv ℝ output w)) :
    unitMultiplicity μ w ((p:ℝ)^3/2) := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast (NeZero.pos p)
  obtain ⟨U,hU,hg⟩ := submersion_volume μ (output_smooth.hasStrictFDerivAt (by simp)) hs
  refine ⟨U ∩ ball w 1,inter_mem hU (ball_mem_nhds w one_pos),?_⟩
  intro V hV hsub
  obtain ⟨a,b,ha,hb,hc⟩ := hg V hV (hsub.trans inter_subset_left)
  have hf {T : Set (Params J p)} (ht : T ⊆ V) : μ T ≠ ∞ :=
    ((measure_mono (ht.trans (hsub.trans inter_subset_right))).trans_lt measure_ball_lt_top).ne
  refine ⟨a * ((p:ℝ)⁻¹)^(p^3), b * (2*(p:ℝ))^(p^3),by positivity,by positivity,?_⟩
  filter_upwards [(approach (inv_pos.mpr pp)).eventually hc,
    (approach (mul_pos two_pos pp)).eventually hc, eventually_mem_nhdsWithin] with ε hlo hhi he
  have hε : 0 < ε := he
  have lo : residualSet output w V ((p:ℝ)⁻¹ * √ε) ⊆ sublevel V ε := by
    rintro x ⟨hx,ht⟩
    rw [heq] at ht
    exact ⟨hx,loss_of_near hε ht⟩
  have hi : sublevel V ε ⊆ residualSet output w V (2*(p:ℝ) * √ε) := by
    rintro x ⟨hx,ht⟩
    exact ⟨hx,by rw [heq];exact near_of_loss hε ht⟩
  constructor
  · rw [mul_assoc,←sqrt_scale p _ hε]
    exact hlo.1.trans (ENNReal.toReal_mono (hf (T := sublevel V ε) fun _ hx => hx.1) (measure_mono lo))
  · rw [mul_assoc,←sqrt_scale p _ hε]
    exact (ENNReal.toReal_mono (hf (T := residualSet output w V (2*(p:ℝ) * √ε)) (fun _ hx => hx.1)) (measure_mono hi)).trans hhi.2

theorem mixed_regular_power {H : ℕ} (hp : 5 ≤ p) (ho : Odd p) (hH : p^2 ≤ H) :
    ∃ w : Params (Slots p (H-p^2)) p, Fintype.card (Slots p (H-p^2)) = H ∧
      output w = target ∧ √(normSq w) < radius p ∧
      (∀ j, active w j ∧ ¬singleFrequency w j) ∧ distinctRays w ∧ noncancelling w ∧
      Function.Surjective (fderiv ℝ output w) ∧
      ∀ ν : Measure (Params (Slots p (H-p^2)) p), ν.IsAddHaarMeasure →
        unitMultiplicity ν w ((p:ℝ)^3/2) := by
  obtain ⟨w,hw,he,hi,hj,hr,hn,hs⟩ := mixed_regular_fit hp ho hH
  exact ⟨w,hw,he,hi,hj,hr,hn,hs,fun ν hν => regular_volume ν he hs⟩

theorem regular_lebesgue {w : Params J p} (heq : output w = target)
    (hs : Function.Surjective (fderiv ℝ output w)) :
    unitMultiplicity volume w ((p:ℝ)^3/2) := by
  letI := params_haar (J:=J) (p:=p)
  exact regular_volume volume heq hs

#print axioms regular_lebesgue
#print axioms regular_volume
#print axioms mixed_regular_power
end
end MAIS.O6
