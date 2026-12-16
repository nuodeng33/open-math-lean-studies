import ParityChartC3Relative
/-! # Appendices C.4–C.5: close the relative density claim from finite history estimates. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal NNReal BoundedContinuousFunction

theorem weak_shift {μs : ℕ → Measure ℝ} {μ : Measure ℝ} (hμ : WeakTests μs μ) (J : ℕ) :
    WeakTests (fun n => μs (n-J)) μ :=
  fun f => (hμ f).comp (tendsto_sub_atTop_nat J)

theorem finite_smul_lebesgue {ν : Measure ℝ} [IsFiniteMeasure ν] {c : ℝ≥0∞} (hc : c ≠ ∞) :
    IsFiniteMeasure (c • ν) := by
  constructor
  rw [smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)

theorem relative_density_from_histories {ν ρ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    {p : ℝ→ℝ} (hp : Measurable p) [IsFiniteMeasure (density ν p)]
    {e g κ : ℝ} (he : 0 ≤ e) (hg : 0 < g) (hκ : 0 ≤ κ) (hκ' : κ < 1)
    (hgap : ∀ᵐ s ∂ν, p s = 0 ∨ g ≤ p s)
    {a i : ℕ → Measure ℝ}
    (ha : WeakTests a ρ) (hi : WeakTests i (density ν p))
    (habs : ∀ᶠ n in atTop, a n ≤ i n + ENNReal.ofReal e • ν ∧
      i n ≤ a n + ENNReal.ofReal e • ν)
    (hrare : ∀ J, ∃ C : ℝ≥0, ∀ᶠ n in atTop,
      a n ≤ (C:ℝ≥0∞) • i (n-J) + ENNReal.ofReal (e*κ^J) • ν) :
    ∃ q : ℝ→ℝ, Measurable q ∧ ρ = density ν q ∧
      ∀ᵐ s ∂ν, 0 ≤ p s ∧ 0 ≤ q s ∧ |q s-p s| ≤ (e/g)*p s := by
  haveI : IsFiniteMeasure (ENNReal.ofReal e • ν) := finite_smul_lebesgue ENNReal.ofReal_ne_top
  have ht : Tendsto (fun J : ℕ => e*κ^J) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ hκ').const_mul e
  refine relative_density_limit hp he hg hgap
    (weak_le_limit ha (weak_add_const hi _) (habs.mono fun _ h => h.1))
    (weak_le_limit hi (weak_add_const ha _) (habs.mono fun _ h => h.2))
    ht ?_
  intro J
  obtain ⟨C,hC⟩ := hrare J
  haveI : IsFiniteMeasure ((C:ℝ≥0∞) • density ν p) := finite_smul_lebesgue ENNReal.coe_ne_top
  haveI : IsFiniteMeasure (ENNReal.ofReal (e*κ^J) • ν) := finite_smul_lebesgue ENNReal.ofReal_ne_top
  exact ⟨C,weak_le_limit ha (weak_add_const (weak_smul_const (weak_shift hi J)
    (C:ℝ≥0∞) ENNReal.coe_ne_top) _) hC⟩

#print axioms relative_density_from_histories


end MAIS.CoinLine.ParityChart
