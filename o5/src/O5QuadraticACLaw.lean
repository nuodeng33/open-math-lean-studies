module

public import O5QuadraticAC

@[expose] public section

/-! The §4 law applies directly to the original integral Clarke
initial-value model, with only the original parameter convergence step
still required. -/
open MAIS.SelectionRadial Filter Set MeasureTheory
open scoped Topology NNReal
namespace MAIS.O5Regular
noncomputable section
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Nontrivial G]
  [Fintype I] [DecidableEq I] [Nonempty I]

theorem quadratic_integral_real_time_selection_of_parameter_limit
    {rate : ℝ} (hrate : 0 < rate) {τ : ℝ≥0} (hτ : 0 < τ)
    (p v : MAIS.SelectionAllOff.Seed I G → ℝ → Params I G)
    (hp : ∀ x, p x 0 = MAIS.SelectionAllOff.init x)
    (hflow : ∀ x, QuadraticIntegralPath rate (p x) (v x))
    (hmeas : ∀ t, Measurable (fun x => p x t))
    (hparams : ∀ x, ∃ y, Tendsto (p x) atTop (𝓝 y)) :
    ∃ (B : MAIS.SelectionAllOff.Seed I G → Key G → ℝ) (E : Set ℝ), E.Countable ∧
      (∀ x k, Tendsto (fun t => quadraticWeight (p x t) k) atTop (𝓝 (B x k))) ∧
      ∀ ε ∉ E, IsProbabilityMeasure (MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε B) ∧
        (∀ S, Tendsto (fun t : ℝ =>
          MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε (fun x => quadraticWeight (p x t)) S)
          atTop (𝓝 (MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε B S))) ∧
        (0 < ε → ε < quadraticCutoff G →
          ∀ S : Set (Key G), 0 < MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε B {S}) :=
  quadratic_real_time_selection_of_parameter_limit hrate hτ p hp
    (fun x => quadratic_path_of_integral_path (hflow x)) hmeas hparams

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.quadratic_integral_real_time_selection_of_parameter_limit
