import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

namespace MF25.EvenAxisReal
open Metric
open scoped NNReal

/-- The two rational inequalities checked on each dyadic box imply a
unique fixed point. In a sup norm a closed ball is the certified box. -/
theorem unique_in_box {X : Type*} [MetricSpace X] [CompleteSpace X]
    (T : X → X) (x : X) (r : ℝ) (hr : 0 ≤ r) (L : ℝ≥0) (hL : L < 1)
    (lip : LipschitzOnWith L T (closedBall x r))
    (hstep : dist (T x) x + L*r ≤ r) :
    ∃! y, y ∈ closedBall x r ∧ T y=y := by
  have hx : x ∈ closedBall x r := mem_closedBall_self hr
  have inv : Set.MapsTo T (closedBall x r) (closedBall x r) := by
    intro y hy
    apply le_trans (dist_triangle (T y) (T x) x)
    have hxy := lip.dist_le_mul y hy x hx
    have hd : dist y x ≤ r := hy
    linarith [mul_le_mul_of_nonneg_left hd L.coe_nonneg]
  have con : ContractingWith L (inv.restrict T _ _) := ⟨hL,lip.mapsToRestrict inv⟩
  obtain ⟨y,hy,h,_,_⟩ := con.exists_fixedPoint' isClosed_closedBall.isComplete inv hx (edist_ne_top _ _)
  refine ⟨y, ⟨hy,h⟩, ?_⟩
  rintro z ⟨hz,hz'⟩
  have fixedZ : Function.IsFixedPt (inv.restrict T _ _) (⟨z,hz⟩ : closedBall x r) := Subtype.ext hz'
  have fixedY : Function.IsFixedPt (inv.restrict T _ _) (⟨y,hy⟩ : closedBall x r) := Subtype.ext h
  exact congrArg Subtype.val (con.fixedPoint_unique' fixedZ fixedY)

#print axioms unique_in_box
end MF25.EvenAxisReal
