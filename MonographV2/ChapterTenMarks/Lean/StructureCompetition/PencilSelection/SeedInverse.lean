module

public import StructureCompetition.PencilSelection.SeedRegular

/-!
# A real analytic branch on the prescribed monomial neighborhood

ONE-DIRECTION.md §1. The inverse is selected on the image of the
open parameter box, and agrees locally with the analytic inverse.
In particular it is analytic even at the boundary of the smaller
closed target box.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open RealProjection
open scoped ContDiff

def seedSolve := Function.invFunOn seedMap (Metric.ball seedCenter jetRadius)

theorem analytic_scalar_test {f : SeedVector → ℝ} (hf : IsPoly f) : ContDiff ℝ ω f := by
  induction hf with
  | const => exact contDiff_const
  | linear L => exact L.toContinuousLinearMap.contDiff
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb

theorem seed_analytic : ContDiff ℝ ω seedMap :=
  contDiff_pi.mpr (fun i => analytic_scalar_test
    ((show seedGood jetSeed from jetSeed_ok).map i).poly)

variable {x y : SeedVector}

theorem seed_regular (hx : x ∈ Metric.ball seedCenter jetRadius) :
    (fderiv ℝ seedMap x).IsInvertible :=
  certified_system.regular hx (seed_analytic.differentiable (by simp) x)

theorem seedSolve_left (hx : x ∈ Metric.ball seedCenter jetRadius) :
    seedSolve (seedMap x) = x :=
  (certified_system.one_to_one.mono Metric.ball_subset_closedBall).leftInvOn_invFunOn hx

theorem seedSolve_analytic (hx : x ∈ Metric.ball seedCenter jetRadius) :
    ContDiffAt ℝ ω seedSolve (seedMap x) := by
  obtain ⟨D,hD⟩ := seed_regular hx
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have h := seed_analytic.contDiffAt (x := x)
  have he : HasFDerivAt seedMap (D : SeedVector →L[ℝ] SeedVector) x := by
    rw [hD];exact (h.differentiableAt hn).hasFDerivAt
  let g := h.localInverse he hn
  have hg : ContDiffAt ℝ ω g (seedMap x) := h.to_localInverse he hn
  have ht : Tendsto g (𝓝 (seedMap x)) (𝓝 x) := by
    simpa only [g,h.localInverse_apply_image he hn] using hg.continuousAt.tendsto
  have hh : ∀ᶠ y in 𝓝 (seedMap x), seedMap (g y) = y :=
    (h.hasStrictFDerivAt he hn).eventually_right_inverse
  apply hg.congr_of_eventuallyEq
  filter_upwards [ht.eventually (Metric.isOpen_ball.mem_nhds hx),hh] with y hy he'
  exact (congrArg seedSolve he'.symm).trans (seedSolve_left hy)

theorem monomial_inverse (hy : ‖y‖ ≤ targetRadius) :
    seedSolve y ∈ Metric.ball seedCenter jetRadius ∧ seedMap (seedSolve y) = y ∧
    (fderiv ℝ seedMap (seedSolve y)).IsInvertible ∧ ContDiffAt ℝ ω seedSolve y := by
  have h := certified_system.hits hy
  have hx : seedSolve y ∈ Metric.ball seedCenter jetRadius := Function.invFunOn_mem h
  have he : seedMap (seedSolve y) = y := Function.invFunOn_eq h
  exact ⟨hx,he,seed_regular hx,by simpa only [he] using seedSolve_analytic hx⟩

end
end StructureCompetition.PencilSelection
