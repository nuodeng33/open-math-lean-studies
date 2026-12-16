import ParityValAssembly
import ParityUniformLatch
import ParitySameSignEnd
import ParityGeneralMain
/-! Paper endpoint, with no abstract obstruction, phase, cutoff, or
nonneutrality hypotheses. The separate Appendix A claim is imported
as an additional public endpoint, not an assumption. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Mixed MeasureTheory Filter Sparse
open scoped Topology
attribute [local instance] netHaar

theorem no_single_actual : ∀ᶠ η : ℝ in 𝓝 0, 0 < η → NoSingle η := by
  filter_upwards [Sparse.aligned_required] with η hh he
  filter_upwards [hh he] with S h U hv hE
  rintro ⟨t,ht,uniq⟩
  obtain ⟨A,B,j,hA,hneg,hclean,hN,hn⟩ :=
    h U hv hE t ht (fun i hi hz => hi (uniq i hz))
  exact hn (hA.phase_of_negative hneg hclean hN)

theorem ray_actual : ∀ᶠ η : ℝ in 𝓝 0, 0 < η → RayInput η := by
  filter_upwards [no_single_actual] with η h he
  exact (ray_exact he).mpr (h he)

theorem strict_mass_actual :
    ∀ᶠ η : ℝ in 𝓝 0, 0 < η →
        ∀ᶠ β : ℝ in atTop, mass (minus η) β < mass (plus η) β := by
  filter_upwards [strict_mass,ray_actual,MAIS.CoinLine.ParityChart.physical_local_XI]
    with η h hr hx he
  exact h he (hr he) (hx he)

theorem paper : PaperStatement :=
  MAIS.CoinLine.ParityChart.paper_of_single_exclusion no_single_actual

/-- Original strict Gaussian probability, without a probability or
dynamical predicate supplied as a hypothesis. -/
def coinProbability (η σ : ℝ) (n : ℕ) : ℝ :=
  (initial 1 ⟨σ^2,sq_nonneg σ⟩).real
    {S : Net 1 | 0 < f (evolve 827 (255499169/1017554298) η S n) (414,0)}

theorem exact_probability (η σ : ℝ) (n : ℕ) :
    coinProbability η σ n = q η σ n := by
  unfold coinProbability q hit Z
  rw [input.2.2.2.2]
  rfl

theorem original_827 :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      (∀ σ, 0 < σ →
        Tendsto (fun k => coinProbability η σ (2*k)) atTop (𝓝 (limitMass η σ 0)) ∧
        Tendsto (fun k => coinProbability η σ (2*k+1)) atTop (𝓝 (limitMass η σ 1))) ∧
      (∀ᶠ σ : ℝ in 𝓝[>] 0, limitMass η σ 1 < limitMass η σ 0) ∧
      (∀ σ : ℝ, 0 < σ → ∀ᶠ s in 𝓝[≠] σ, limitMass η s 0 ≠ limitMass η s 1) ∧
      (∀ᶠ σ : ℝ in 𝓝[>] 0, ¬ ∃ l : ℝ, Tendsto (coinProbability η σ) atTop (𝓝 l)) := by
  have heq : coinProbability = q := funext fun η => funext fun σ =>
    funext fun n => exact_probability η σ n
  rw [heq]
  exact paper

#print axioms no_single_actual
#print axioms ray_actual
#print axioms strict_mass_actual
#print axioms paper
#print axioms exact_probability
#print axioms original_827
#print axioms MAIS.CoinLine.ParityGeneral.claim
#print axioms MAIS.CoinLine.ParityGeneral.equation_A2
#print axioms MAIS.CoinLine.ParityGeneral.both_parities
#print axioms MAIS.CoinLine.ParityChart.B_obstructions
#print axioms MAIS.CoinLine.ParityChart.B_few_words
#print axioms MAIS.CoinLine.ParityChart.C_blocks
#print axioms MAIS.CoinLine.ParityChart.physical_local_XI

end MAIS.CoinLine.Parity.Original
