module

public import StructureCompetition.IsolatedGaps.PlaneSigns

/-! Convexity of each actual complementary component on every fixed cubic–quartic plane. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module Set
open scoped Polynomial
noncomputable section

lemma segment_avoids {S U : Set Plane} (hr : Ruled S) (hu : IsPreconnected U)
    (hs : U ⊆ Sᶜ) {x y : Plane} (hx : x ∈ U) (hy : y ∈ U) :
    segment ℝ x y ⊆ Sᶜ := by
  rintro _ ⟨a,b,ha,hb,he,rfl⟩ hz
  let z := a • x + b • y
  obtain ⟨v,hv,hl⟩ := hr z hz
  have hc : ContinuousOn (side v z) U := (show Continuous (side v z) by
    unfold side;fun_prop).continuousOn
  have hh : 0 ∈ side v z '' U := by
    rcases opposite_sides ha hb he (side_mix he v x y) with h|h
    · exact hu.intermediate_value hx hy hc h
    exact hu.intermediate_value hy hx hc h
  obtain ⟨p,hp,h⟩ := hh
  obtain ⟨r,rfl⟩ := side_zero hv h
  exact hs hp (hl r)

theorem Ruled.convex_component {S : Set Plane} (hr : Ruled S) (p : Plane) :
    Convex ℝ (connectedComponentIn Sᶜ p) := by
  rw [convex_iff_segment_subset]
  intro x hx y hy
  have hu := segment_avoids hr isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ p) hx hy
  rw [connectedComponentIn_eq hx]
  exact (convex_segment x y).isPreconnected.subset_connectedComponentIn
    (left_mem_segment ℝ x y) hu

theorem convex_gaps (l : Level) (c : ℝ) (x : VectorAt l.degree) (u : Plane) :
    Convex ℝ (connectedComponentIn
      {v : Plane | x + perturb l.degree v ∉ closure (augmented l c)} u) :=
  (plane_ruled (S := augmented l c) (fun _ h => all_lines h) x).convex_component u

theorem low_addition (l : Level) (c : ℝ) {x : VectorAt l.degree} (hx : x ∈ augmented l c)
    {p : ℝ[X]} (hp : p.natDegree ≤ 2) : x + coordinates (l.degree+1) p ∈ augmented l c := by
  obtain ⟨t,ht⟩ := all_lines hx
  exact ht p (old_mem (first_of_degree hp))

theorem low_closed (l : Level) (c : ℝ) {x : VectorAt l.degree} (hx : x ∈ closure (augmented l c))
    {p : ℝ[X]} (hp : p.natDegree ≤ 2) : x + coordinates (l.degree+1) p ∈ closure (augmented l c) :=
  map_mem_closure (f := fun y : VectorAt l.degree => y + coordinates (l.degree+1) p)
    (by fun_prop) hx (fun _ h => low_addition l c h hp)

end

end StructureCompetition.IsolatedGaps
