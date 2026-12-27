module

public import StructureCompetition.Physical45.Ordering
public import StructureCompetition.Marks45.Box

/-! NIL-PHYSICAL-44. One coordinate system for all boxes. The four box coordinates use the nilpotent table even for nonzero τ. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps Transition45 Marks45 Set
open scoped Polynomial
noncomputable section

open scoped ContDiff

def chart (x : Normal) := decodeBox (arrange x)
def unchart (z : Chart) := rearrange (encodeBox z)

lemma positive_arrange {x : Normal} (h : 0 < x.2.1) : positiveGap (arrange x) := h

theorem unchart_chart {x : Normal} (h : 0 < x.2.1) : unchart (chart x) = x := by
  rw [unchart,chart,box_encode (positive_arrange h),rearrange_arrange]

theorem chart_unchart {z : Chart} (h : 0 < discriminant z) : chart (unchart z) = z := by
  rw [chart,unchart,arrange_rearrange,box_decode h]

theorem chart_inj {η a L : ℝ} (hp : 0 < η) : InjOn chart (box a η L) := by
  intro x hx y hy eq
  exact (unchart_chart (hp.trans_le hx.2.1.1)).symm.trans
    ((congrArg unchart eq).trans (unchart_chart (hp.trans_le hy.2.1.1)))

theorem chart_pure (x : Normal) : shape 0 (chart x) = x.1 := by
  change boxShape 0 (arrange x) = _
  rw [box_pure]
  funext i
  fin_cases i <;> rfl

theorem chart_actual (y : Center) (τ : ℝ) (x : Normal) :
    y.physicalShape chart (τ,x) = y.proj4 (y.lower τ (chart x)) :=
  y.observed _ _

theorem chart_zero (y : Center) (x : Normal) : y.physicalShape chart (0,x) = x.1 := by
  change shape (physicalTable y.a y.b y.c 0) (chart x) = x.1
  rw [table_zero,chart_pure]

theorem chart_disc (x : Normal) : discriminant (chart x) = x.2.1^2 := box_disc _

theorem chart_roots {x : Normal} (h : 0 < x.2.1) :
    plus (chart x) = (x.2.2 33 + x.2.1)/2 ∧ minus (chart x) = (x.2.2 33 - x.2.1)/2 :=
  box_positions (positive_arrange h)

theorem chart_smooth : ContDiff ℝ ω chart :=
  decode_smooth.comp ordering.toContinuousLinearEquiv.contDiff

end
end StructureCompetition.Physical45
