module

public import O5ActualProjection

@[expose] public section

/-! Transfer the physical endpoint alternatives (zero tail, or a
nonzero limit after positive radial rescaling) to the actual real-time
projection law. The trajectory analysis that supplies those alternatives
is not an assumption-free consequence of this file. -/
open Set Filter Topology MeasureTheory MAIS.SelectionRadial MAIS.SelectionNonzeroLimit
open MAIS.SelectionSupport
namespace MAIS.O5Regular
noncomputable section
variable {G I : Type} [Group G] [Fintype G] [Fintype I]

omit [Group G] [Fintype I] in
theorem logitNorm_pos_smul {a : ℝ} (ha : 0 ≤ a) (v : LogitTable G) :
    logitNorm (a • v) = a * logitNorm v := by
  unfold logitNorm
  simp_rw [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
  rw [mul_div_assoc,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha]

omit [Group G] [Fintype I] in
theorem normalized_pos_smul {a : ℝ} (ha : 0 < a) (v : LogitTable G) :
    MAIS.SelectionNonzeroLimit.normalize (a • v) = MAIS.SelectionNonzeroLimit.normalize v := by
  funext j k l
  simp only [MAIS.SelectionNonzeroLimit.normalize,Pi.smul_apply,smul_eq_mul,logitNorm_pos_smul ha.le]
  exact mul_div_mul_left _ _ ha.ne'

variable [DecidableEq G]

theorem positive_scale_invariant {a : ℝ} (ha : 0 < a) (v : LogitTable G) (k : Key G) :
    spectralWeight (labelOf G) (Subtype.val : Species G → G → ℂ) (a • v) k =
      spectralWeight (labelOf G) (Subtype.val : Species G → G → ℂ) v k := by
  rw [paper_projection,paper_projection,normalized_pos_smul ha]

theorem weight_zero_tensor (k : Key G) :
    spectralWeight (labelOf G) (Subtype.val : Species G → G → ℂ) (0 : LogitTable G) k = 0 := by
  simp [spectralWeight,classWeight,characterPairing]

/-- The three endpoint cases in the manuscript, after the constant
rescaling a=1 combines the nonzero parameter endpoint with the nonzero
exponential or resonant logit profile. -/
def HasTerminalLogits (p : ℝ → Params I G) : Prop :=
  (∀ᶠ t in atTop, centeredLogits (p t) = 0) ∨
  ∃ (a : ℝ → ℝ) (V : LogitTable G), (∀ᶠ t in atTop, 0 < a t) ∧ V ≠ 0 ∧
    Tendsto (fun t => a t • centeredLogits (p t)) atTop (𝓝 V)

omit [DecidableEq G] in
theorem terminal_nonzero_parameter {rate : ℝ} (hr : 0 < rate)
    {p : ℝ → Params I G} {p₀ : Params I G} (hn : p₀ ≠ 0)
    (hcrit : 0 ∈ clarke rate p₀) (hp : Tendsto p atTop (𝓝 p₀)) :
    HasTerminalLogits p := by
  exact Or.inr ⟨fun _ => 1, centeredLogits p₀,
    Eventually.of_forall (fun _ => one_pos),centeredLogits_ne_zero hr hn hcrit,
    by simpa only [one_smul, Function.comp_def] using
      ((continuous_centeredLogits.tendsto p₀).comp hp)⟩

theorem terminal_weight_limit {p : ℝ → Params I G} (h : HasTerminalLogits p) :
    ∃ B : Key G → ℝ, ∀ k, Tendsto (fun t => weight G (p t) k) atTop (𝓝 (B k)) := by
  rcases h with h | ⟨a,V,ha,hV,hlim⟩
  · refine ⟨fun _ => 0,fun k => tendsto_const_nhds.congr' ?_⟩
    filter_upwards [h] with t ht
    simp [weight,ht,weight_zero_tensor]
  · refine ⟨spectralWeight (labelOf G) Subtype.val V,fun k => ?_⟩
    have hc := (continuousAt_spectralWeight (labelOf G) Subtype.val k hV).tendsto
    refine (hc.comp hlim).congr' ?_
    filter_upwards [ha] with t ht
    exact positive_scale_invariant ht (centeredLogits (p t)) k

theorem measurable_weight (k : Key G) : Measurable (fun p : Params I G => weight G p k) := by
  have h (j : Species G) :
      Measurable (fun p : Params I G => ‖characterPairing (centeredLogits p) j.val‖ /
        logitNorm (centeredLogits p)) :=
    ((continuous_characterPairing j.val).comp continuous_centeredLogits).norm.measurable.div
      ((continuous_logitNorm (G:=G)).comp continuous_centeredLogits).measurable
  unfold weight spectralWeight classWeight
  exact (Finset.measurable_fun_sum _ fun j _ => (h j).pow_const 2).sqrt

theorem real_time_law {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : Ω → ℝ → Params I G)
    (hmeas : ∀ t, Measurable (fun x => p x t))
    (hterminal : ∀ x, HasTerminalLogits (p x)) :
    ∃ (limit : Ω → Key G → ℝ) (excluded : Set ℝ), excluded.Countable ∧
      (∀ x k, Tendsto (fun t => weight G (p x t) k) atTop (𝓝 (limit x k))) ∧
      ∀ ε ∉ excluded, IsProbabilityMeasure (MAIS.SelectionLaw.law μ ε limit) ∧
        ∀ event, Tendsto (fun t : ℝ => MAIS.SelectionLaw.law μ ε
          (fun x => weight G (p x t)) event) atTop
          (𝓝 (MAIS.SelectionLaw.law μ ε limit event)) := by
  choose limit hlim using fun x => terminal_weight_limit (hterminal x)
  obtain ⟨exc,he,hlaw⟩ := MAIS.SelectionLaw.exists_countable_threshold_exception μ
    (fun t k => (measurable_weight (I:=I) k).comp (hmeas t)) hlim
  exact ⟨limit,exc,he,hlim,hlaw⟩

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.terminal_weight_limit
#print axioms MAIS.O5Regular.real_time_law
