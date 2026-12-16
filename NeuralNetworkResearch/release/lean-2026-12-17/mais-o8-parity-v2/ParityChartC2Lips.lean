import ParityChartC2Base

/-! # Joint Lipschitz bounds of the true C.2 paired map on a compact convex slab. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

theorem pairPlane_compact_lip {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3} {m : Choice}
    {B : Set Box} (hB : IsCompact B) (hcB : Convex ℝ B)
    (hR : ∀ z ∈ B, rate η b m 1 z ≠ 0 ∧
      rate η b Length827Bridge.full (-1) (orthoStep η b m 1 z) ≠ 0) :
    ∃ C ≥ 0, ∀ u ∈ B, ∀ v ∈ B,
      dist (pairPlane η b m u) (pairPlane η b m v) ≤ C*dist u v := by
  have hf (z : Box) (hz : z ∈ B) := pairPlane_analytic (hR z hz).1 (hR z hz).2
  have hc : ContinuousOn (fun z : Box => ‖fderiv ℝ (pairPlane η b m) z‖) B := by
    intro z hz
    have hD : ContDiffAt ℝ 1 (pairPlane η b m) z := (hf z hz).contDiffAt
    exact ((hD.fderiv_right (m:=0) (by norm_num)).continuousAt.norm).continuousWithinAt
  obtain ⟨D,hD⟩ := (hB.image_of_continuousOn hc).bddAbove
  refine ⟨max 0 D,le_max_left _ _,fun u hu v hv => ?_⟩
  rw [dist_eq_norm,dist_eq_norm]
  apply hcB.norm_image_sub_le_of_norm_fderiv_le (fun z hz => (hf z hz).differentiableAt) _ hv hu
  intro z hz
  exact (hD ⟨z,hz,rfl⟩).trans (le_max_right _ _)

theorem eventual_small_closed_radius {p : ℝ → Prop} (h : ∀ᶠ r in 𝓝 (0:ℝ), p r)
    {Rmax : ℝ} (hR : 0 < Rmax) :
    ∃ R > 0, R ≤ Rmax ∧ ∀ r ∈ Icc 0 R, p r := by
  obtain ⟨d,hd,h⟩ := Metric.eventually_nhds_iff.mp h
  let R := min Rmax (d/2)
  refine ⟨R,lt_min hR (by positivity),min_le_left _ _,?_⟩
  intro r hr
  apply h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hr.1]
  exact (hr.2.trans (min_le_right _ _)).trans_lt (by linarith)

#print axioms pairPlane_compact_lip


end MAIS.CoinLine.ParityChart
