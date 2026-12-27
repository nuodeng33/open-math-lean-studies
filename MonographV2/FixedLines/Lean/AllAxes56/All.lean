import AllAxes56.Transfer
import AllAxes56.Table

/-! Both signs of every sufficiently small nonzero leading perturbation,
with no condition on the degree-55 row or any other lower row. -/
namespace AllAxes56
open Polynomial MultiplicationBudget Filter Topology Metric
open MF25.ChapterSix.UpperComplete Ch6Upper.Plane56.ThinError MultiplicationBudget.DropUnion
open Ch6Upper.Plane56.Axis
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem boundary_both_signs (P : ℝ[X]) (hd : P.natDegree ≤ 55) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, ε ≠ 0 → |ε| < δ →
        Computes (inputs ℝ) 8 (P + C ε * X^56) :=
  both_signs all_axes P hd

theorem boundary_exact (x : BoundarySpace) (hx : x 56 = 0) :
    ∀ᶠ ε : ℝ in 𝓝[≠] 0, avoidDecode (vary x 56 ε) ∈ full56 :=
  both_vector all_axes x hx

theorem leading_strict (x : BoundarySpace) (hx : x 56 ≠ 0) :
    infDist x (completed full56) < |x 56| :=
  strict_distance all_axes x hx

#print axioms boundary_both_signs
#print axioms boundary_exact
#print axioms leading_strict
end AllAxes56
