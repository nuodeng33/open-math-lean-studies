module

public import StructureCompetition.Physical45.Guards
public import StructureCompetition.Physical45.Slice
public import StructureCompetition.Marks45.BoxDerivative

/-! NIL-PHYSICAL-44. Reduce every slice test to the original symmetric chart in all 39 interpolation variables. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps Topology Filter Marks45 Transition45
open scoped Polynomial
noncomputable section

theorem chart_guard {z : Chart} (hs : Strict z) :
    guards chart ∈ 𝓝 ((0 : ℝ),unchart z) := by
  apply guards_open.mem_nhds
  change Strict (chart (unchart z))
  rwa [chart_unchart hs.distinct]

theorem unchart_pos {z : Chart} (hp : 0 < discriminant z) : 0 < (unchart z).2.1 :=
  encode_positive hp

theorem unchart_shape {z : Chart} (hp : 0 < discriminant z) :
    (unchart z).1 = shape 0 z :=
  (chart_pure _).symm.trans (congrArg (shape 0) (chart_unchart hp))

namespace Center
variable (y : Center)

lemma slice_chart (τ : ℝ) : (fun a => y.physicalMap chart (τ,a)) =
    boxMap (y.tableAt τ) ∘ arrange := rfl

lemma chart_regular {x : Normal} (h : 0 < x.2.1) (τ : ℝ) :
    Transition45.Regular (y.physicalMap chart) (τ,x) ↔
      Marks45.Regular (model (y.tableAt τ)) (chart x) := by
  rw [regular_iff_slice (y.path_smooth.differentiable (by simp) (τ,x)),y.slice_chart,
    ordered_regular]
  exact box_regular (positive_arrange h) _

lemma table_at_zero : y.tableAt 0 = 0 := table_zero ..

lemma nil_regular {z : Chart} (hp : 0 < discriminant z)
    (h : Marks45.Regular (model 0) z) :
    Transition45.Regular (y.physicalMap chart) (0,unchart z) := by
  rw [y.chart_regular (unchart_pos hp),y.table_at_zero,chart_unchart hp]
  exact h

lemma nil_chart (x : Normal) : y.physicalMap chart (0,x) = model 0 (chart x) := by
  change model (y.tableAt 0) _ = _
  rw [y.table_at_zero]

end Center

end
end StructureCompetition.Physical45
