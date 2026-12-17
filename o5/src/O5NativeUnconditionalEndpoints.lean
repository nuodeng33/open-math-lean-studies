module

public import O5MainAnalyticAdapter
public import PinnedDonorCheck

@[expose] public section

/-! Original O5 laws with the full analytic premise proved on the same pinned kernel. -/
open Filter MeasureTheory
open scoped Topology NNReal ENNReal
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFaceOperator MAIS.SelectionPositiveBarrier
open MAIS.O5Regular MAIS.O5ReluSelection MAIS.O5SlopeCoordinates
open MAIS.SelectionNonzeroLimit MAIS.SelectionNonDirac

namespace MAIS.O5Native
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]
  [DecidableEq G] [Nontrivial G] [Nonempty I]

theorem original_relu_selection
    {rate : ℝ} (hRate : 0 < rate) {τ : ℝ≥0} (hτ : 0 < τ)
    (p v : MAIS.SelectionAllOff.Seed I G → ℝ → Params I G)
    (hm : ∀ t, Measurable (fun s => p s t))
    (htraj : ∀ s, p s 0 = MAIS.SelectionAllOff.init s ∧ Traj rate (p s) (v s)) :
    ∃ (limit : MAIS.SelectionAllOff.Seed I G → Key G → ℝ) (exceptions : Set ℝ),
      exceptions.Countable ∧
      (∀ ε ∉ exceptions, IsProbabilityMeasure (MAIS.SelectionLaw.law
        (MAIS.SelectionAllOff.law τ) ε limit) ∧
        ∀ event, Tendsto (fun t : ℝ => MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε
          (fun x => weight G (p x t)) event) atTop
          (𝓝 (MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε limit event))) ∧
      ∀ ε ∉ exceptions, 0 < ε →
        ε * (∑ j : Species G, (dim G j.val : ℝ)) < min rate (κ G / 2) →
        0 < MAIS.SelectionGaussianQuantitative.p1 I G τ ∧
        ((2:ℝ≥0∞)⁻¹)^(2 * Fintype.card I * Fintype.card G) ≤
          MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε limit {∅} ∧
        MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε limit {∅} ≤
          1 - ENNReal.ofReal (MAIS.SelectionGaussianQuantitative.p1 I G τ) ∧
        ∀ S : Set (Key G), MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε limit ≠
          Measure.dirac S :=
  MAIS.O5MainGate.original_relu_selection_of_euclidean_slope exactEuclideanAnalyticSlope
    hRate hτ p v hm htraj

theorem original_square_selection
    {rate : ℝ} (hRate : 0 < rate) {τ : ℝ≥0} (hτ : 0 < τ)
    (p v : MAIS.SelectionAllOff.Seed I G → ℝ → Params I G)
    (hp : ∀ x, p x 0 = MAIS.SelectionAllOff.init x)
    (hflow : ∀ x, QuadraticIntegralPath rate (p x) (v x))
    (hmeas : ∀ t, Measurable (fun x => p x t)) :
    ∃ (B : MAIS.SelectionAllOff.Seed I G → Key G → ℝ) (E : Set ℝ), E.Countable ∧
      (∀ x k, Tendsto (fun t => quadraticWeight (p x t) k) atTop (𝓝 (B x k))) ∧
      ∀ ε ∉ E, IsProbabilityMeasure (MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε B) ∧
        (∀ S, Tendsto (fun t : ℝ =>
          MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε (fun x => quadraticWeight (p x t)) S)
          atTop (𝓝 (MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε B S))) ∧
        (0 < ε → ε < quadraticCutoff G →
          ∀ S : Set (Key G), 0 < MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε B {S}) := by
  exact MAIS.O5MainGate.original_square_selection_of_euclidean_slope exactEuclideanAnalyticSlope
    hRate hτ p v hp hflow hmeas

#print axioms original_relu_selection
#print axioms original_square_selection
end
end MAIS.O5Native
