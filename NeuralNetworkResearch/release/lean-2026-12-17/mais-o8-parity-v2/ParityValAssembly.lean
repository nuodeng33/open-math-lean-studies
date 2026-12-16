import ParityValCriterion
import ParityChartB1Finite
import ParityChartB1Parameter
/-! All transverse and local mass estimates are unconditional. The
low-energy single-gate exclusion is a *separate* dynamical question. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open Filter
open scoped Topology
open MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original

theorem B_obstructions : FiniteObstructions :=
  finite_obstructions_of_actual_criteria (Val.cut_criterion actualT_tendsto actualT_ne)
    (Val.loop_criterion actualT_tendsto actualT_ne)

theorem B_few_words : FewWords := few_words_of_finite B_obstructions

theorem C_blocks : ∀ᶠ η : ℝ in 𝓝 0, 0 < η → PhysicalBlocks η :=
  geometric_suffices (geometric_of_pointwise (pointwise_of_few_words B_few_words))

theorem physical_local_XI : ∀ᶠ η : ℝ in 𝓝 0, 0 < η → LocalXI η := by
  filter_upwards [local_of_blocks,C_blocks] with η hl hb he
  exact hl he (hb he)

theorem paper_of_single_exclusion (hr : ∀ᶠ η in 𝓝 (0:ℝ), 0 < η → NoSingle η) :
    PaperStatement := paper_of_noSingle_and_blocks hr C_blocks

#print axioms B_obstructions
#print axioms B_few_words
#print axioms C_blocks
#print axioms physical_local_XI
#print axioms paper_of_single_exclusion

end MAIS.CoinLine.ParityChart
