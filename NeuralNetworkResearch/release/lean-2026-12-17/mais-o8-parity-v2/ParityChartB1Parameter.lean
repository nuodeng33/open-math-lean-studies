import ParityChartB1Step

/-! The physical coefficient fed to the fixed-length hyperreal limit. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open Filter
open scoped Topology

theorem actualT_tendsto : Tendsto actualT (𝓝 (0:ℝ)) (𝓝 0) := by
  have h : Continuous actualT := by unfold actualT sideScale; fun_prop
  have h0 : actualT 0=0 := by simp [actualT,sideScale]
  have ht : Tendsto actualT (𝓝 (0:ℝ)) (𝓝 (actualT 0)) := h.continuousAt
  rwa [h0] at ht

theorem actualT_ne {η : ℝ} (hη : 0<η) : actualT η ≠ 0 :=
  pow_ne_zero _ (div_ne_zero (side_pos hη).ne' hiddenD_ne)

#print axioms actualT_tendsto
#print axioms actualT_ne


end MAIS.CoinLine.ParityChart
