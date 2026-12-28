module

public import SevenSectionMark

@[expose] public section

/-! The inverse in the ambient 45 coordinates lifts to an actual right inverse of the 43-chart. -/
namespace Chapter10.WeakJacobian.Paper.SquareChart
open Filter Topology
open StructureCompetition.SignedGluing StructureCompetition.SevenMarks
noncomputable section
set_option maxHeartbeats 1800000

def lift (b : Data) (u v : Raw45 → ℝ) (z : Raw45) : Source :=
  (background (rawData z) - background b,markPoint u z,markPoint v z)

theorem full_from_graph (x : Raw45) (g : Target → Raw45) (u v : Raw45 → ℝ)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (gu : armGuard (rawData x) (u x)) (gv : armGuard (rawData x) (v x))
    (hg : DifferentiableAt ℝ g (rawData x).ordinary)
    (start : g (rawData x).ordinary = x)
    (solve : ∀ᶠ y in 𝓝 (rawData x).ordinary,
      (rawData (g y)).ordinary = y ∧ some (u (g y)) ∈ (rawData (g y)).positions ∧
      some (v (g y)) ∈ (rawData (g y)).positions ∧ u (g y) ≠ v (g y)) :
    (rawData x).full (selected (rawData x) (u x)) (selected (rawData x) (v x)) := by
  have near := solve.self_of_nhds
  rw [start] at near
  have sm : DifferentiableAt ℝ (lift (rawData x) u v) x :=
    ((background_smooth x).sub (differentiableAt_const (background (rawData x)))).prodMk
      ((markPoint_smooth hu gu).prodMk (markPoint_smooth hv gv))
  have hsm : DifferentiableAt ℝ (lift (rawData x) u v) (g (rawData x).ordinary) := by
    rw [start]
    exact sm
  refine full_of_section _ _ _ (lift (rawData x) u v ∘ g)
    (selected_mem gu near.2.1) (selected_mem gv near.2.2.1)
    (fun h => near.2.2.2 (Option.some.inj h)) (hsm.comp _ hg) ?_ ?_
  · simp only [Function.comp_apply,start,lift,sub_self,StructureCompetition.SevenMarks.centerPoint,markPoint]
  have ht : Tendsto g (𝓝 (rawData x).ordinary) (𝓝 x) := by
    have t := hg.continuousAt.tendsto
    rw [start] at t
    exact t
  filter_upwards [solve,ht.eventually (guard_near hu gu),ht.eventually (guard_near hv gv)]
    with y hy py qy
  have e := chart_exact (rawData x) (rawData (g y)) _ _
    (selected_mem py hy.2.1) (selected_mem qy hy.2.2.1)
    (fun h => hy.2.2.2 (Option.some.inj h))
  exact (congrArg Data.ordinary e).trans hy.1

#print axioms full_from_graph
end
end Chapter10.WeakJacobian.Paper.SquareChart
