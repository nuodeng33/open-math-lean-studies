module
public import Ch6Upper.Plane56AxisSeed
public import Ch6Upper.Plane56AxisInverse

@[expose] public section

/-! The degree-55 boundary test in ordinary Euclidean coefficients.
Only the eight recorded products are charged. -/
namespace Ch6Upper.Plane56.Axis
open Polynomial StructureCompetition.IsolatedGaps StructureCompetition.PencilSelection
open MF25.ChapterSix.UpperComplete Ch6Upper.Plane56.ThinError MultiplicationBudget.DropUnion
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

theorem axis_seed : AxisSeed := by
  intro t ht
  obtain ⟨q,hcomp,dq,h56,h55,hrow⟩ := centered_readout t (fun i => by
    rw [translated_axis]
    exact ht i)
  obtain ⟨V,hp,hq⟩ := initial_iff.mp hcomp
  have hw := program_contains hp
  exact ⟨V,q,hp,hw initial_one,hw initial_X,square_of_output hp hq (by rw [h56]; norm_num),
    hq,dq,h56,h55,hrow⟩

theorem boundary_criterion (x : BoundarySpace) (ha : x 56 ≠ 0)
    (hb : x 55 ≠ 0) (h : smallRatios x) : avoidDecode x ∈ full56 :=
  boundary_input_of_axis_seed axis_seed x ha hb h

theorem small_in_full (x : BoundarySpace) (ha : x 56 ≠ 0)
    (hb : x 55 ≠ 0) (h : smallRatios x) : x ∈ completed full56 :=
  subset_closure (s:=lift full56) (boundary_criterion x ha hb h)

#print axioms axis_seed
#print axioms boundary_criterion
#print axioms small_in_full
end
end Ch6Upper.Plane56.Axis
