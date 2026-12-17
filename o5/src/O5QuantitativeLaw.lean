module

public import O5Quantitative

@[expose] public section

/-! Preserve the exact p₀/p₁ two-sided bounds through the generic threshold
law limit, with the not-yet-formalized existence of limiting weights visible. -/
open Set Filter Topology MeasureTheory MAIS.SelectionRadial MAIS.SelectionNonzeroLimit
  MAIS.SelectionAllOff MAIS.SelectionLaw MAIS.SelectionNonDirac MAIS.SelectionPositiveBarrier
open scoped ENNReal NNReal
namespace MAIS.SelectionGaussianQuantitative
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [Group G] [DecidableEq G] [Nonempty I] [Nontrivial G]
variable {J K : Type*} [Fintype J] [DecidableEq K] [Finite K]

theorem conditional_quantitative_law {τ : ℝ≥0} (hτ : 0 < τ)
    (χ : J → G → ℂ) (cls : J → K) (d : J → ℕ)
    (hχ : ∀ x : G, (∑ i, (d i : ℝ) * (χ i x).re) =
      (if x = 1 then (Fintype.card G : ℝ) else 0) - 1)
    {rate ε : ℝ} (hr : 0 < rate) (he : 0 < ε)
    (hε : ε * (∑ i, (d i : ℝ)) < min rate (κ G / 2))
    (p v : Seed I G → ℝ → Params I G)
    (htraj : ∀ x, p x 0 = init x ∧ Traj rate (p x) (v x))
    {limit : Seed I G → K → ℝ}
    (hw : ∀ (t : ℕ) k, Measurable (fun x => spectralWeight cls χ (centeredLogits (p x t)) k))
    (ht : ∀ x k, Tendsto (fun t : ℕ => spectralWeight cls χ (centeredLogits (p x t)) k)
      atTop (𝓝 (limit x k)))
    (hex : ε ∉ exceptionalThresholds (SelectionAllOff.law τ) limit) :
    0 < p1 I G τ ∧ ((2:ℝ≥0∞)⁻¹)^(2 * Fintype.card I * Fintype.card G) ≤
      SelectionLaw.law (SelectionAllOff.law τ) ε limit {∅} ∧
    SelectionLaw.law (SelectionAllOff.law τ) ε limit {∅} ≤ 1-ENNReal.ofReal (p1 I G τ) ∧
    ∀ S : Set K, SelectionLaw.law (SelectionAllOff.law τ) ε limit ≠ Measure.dirac S := by
  let a := min rate (κ G / 2)
  have hK := κ_pos G
  have ha : 0 < a := lt_min hr (by linarith)
  have ha' : a ≤ κ G / 2 := min_le_right _ _
  have hA := conditional_nonDirac hτ χ cls d hχ ha (min_le_left _ _)
    (ha'.trans_lt (by linarith)) he hε p v htraj hw ht hex
  have hB := quantitative_basin_mass (I:=I) hτ ha'
  exact ⟨hB.1,hA.1,hA.2.1.trans (tsub_le_tsub_left hB.2 _),hA.2.2⟩

end
end MAIS.SelectionGaussianQuantitative
#print axioms MAIS.SelectionGaussianQuantitative.conditional_quantitative_law
