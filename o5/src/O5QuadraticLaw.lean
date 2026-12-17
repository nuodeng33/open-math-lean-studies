module

public import O5QuadraticCriticalLimit

@[expose] public section

/-! The exact quadratic real-time selection law and full support from
parameter convergence alone, for the paper's physical measurable choice. -/
open MAIS.SelectionRadial Filter Set MeasureTheory
open scoped Topology NNReal
namespace MAIS.O5Regular
noncomputable section
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Nontrivial G]
  [Fintype I] [DecidableEq I] [Nonempty I]

theorem quadratic_real_time_selection_of_parameter_limit
    {rate : ℝ} (hrate : 0 < rate) {τ : ℝ≥0} (hτ : 0 < τ)
    (p : MAIS.SelectionAllOff.Seed I G → ℝ → Params I G)
    (hp : ∀ x, p x 0 = MAIS.SelectionAllOff.init x)
    (hpath : ∀ x, QuadraticPath rate (p x))
    (hmeas : ∀ t, Measurable (fun x => p x t))
    (hparams : ∀ x, ∃ y, Tendsto (p x) atTop (𝓝 y)) :
    ∃ (B : MAIS.SelectionAllOff.Seed I G → Key G → ℝ) (E : Set ℝ), E.Countable ∧
      (∀ x k, Tendsto (fun t => quadraticWeight (p x t) k) atTop (𝓝 (B x k))) ∧
      ∀ ε ∉ E, IsProbabilityMeasure (MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε B) ∧
        (∀ S, Tendsto (fun t : ℝ =>
          MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε (fun x => quadraticWeight (p x t)) S)
          atTop (𝓝 (MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε B S))) ∧
        (0 < ε → ε < quadraticCutoff G →
          ∀ S : Set (Key G), 0 < MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε B {S}) := by
  have hB (x : MAIS.SelectionAllOff.Seed I G) :
      ∃ B : Key G → ℝ, ∀ k, Tendsto (fun t => quadraticWeight (p x t) k) atTop (𝓝 (B k)) := by
    obtain ⟨q,hq⟩ := hparams x
    exact terminal_quadratic_of_parameter_limit hrate (hpath x) hq
  choose B hB using hB
  let μ := MAIS.SelectionAllOff.law (I:=I) (G:=G) τ
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (MAIS.SelectionGaussianSupport.iidGaussian (Fin 3 × I × G) τ))
  obtain ⟨E,hE,hP⟩ := MAIS.SelectionLaw.exists_countable_threshold_exception μ
    (fun t k => (measurable_quadraticWeight k).comp (hmeas t)) hB
  exact ⟨B,E,hE,hB,fun ε hε => ⟨(hP ε hε).1,(hP ε hε).2,
    fun hpos hcut S => quadratic_full_support_of_limits hpos hcut hrate hτ p hp hpath hmeas hB S⟩⟩

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.quadratic_real_time_selection_of_parameter_limit
