import ParityB6Original
import ParityB5CommonBox

/-! The B.5 common-box argument applied to the fixed B.6 block and
small-step window. In particular the proof does not reimpose
transcendence of the step when passing from a point to a square. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart.B6
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Mixed MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original
open MAIS.CoinLine.ParityChart MAIS.CoinLine.Parity.History MAIS.CoinLine.ParityChart.B5

/-- One fixed length serves all sufficiently small positive real steps;
at each actual step and base curvature and nonsingular compact chart,
the size of the common starting box may depend on those choices. The
bound counts distinct words even when their traces and parameters vary. -/
theorem original_finite_block_common_box (b : OrthonormalBasis (Fin 3) ℝ E3)
    (hb : b 0=unitAxis) {ξ : ℝ} (hξ : 0<ξ) (L : ℕ) :
    ∃ j : ℕ, 0<j ∧ L≤j ∧
      ∀ᶠ η : ℝ in 𝓝 0, 0<η → ∀ (ζ₀ : ℝ) (K : Set Plane) (hK : IsCompact K),
        maxWords (boxMap η ζ₀ b K hK) (guards η ζ₀ b) j ≤ exp (ξ*j) ∧
        ∀ δ > (0:ℝ), ∃ e : ℝ, 0<e ∧ e<1 ∧ ∀ x∈K,
          ((perturbedWords η ζ₀ δ b K j (e,x)).card : ℝ) ≤ exp (ξ*j) := by
  letI : Nonempty (OpenMasks b) := ⟨(arbitrary_gate_open_mask hb 0).choose⟩
  obtain ⟨j,hj,hL,hF⟩ := original_finite_block b hb hξ L
  refine ⟨j,hj,hL,?_⟩
  filter_upwards [hF] with η hη he ζ₀ K hK
  have hh := hη he ζ₀ K hK
  exact ⟨hh,fun δ hδ => perturbation_for_common_box hδ hK hh⟩

#print axioms original_finite_block_common_box
end MAIS.CoinLine.ParityChart.B6
end

