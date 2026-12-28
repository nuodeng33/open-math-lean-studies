module

public import StructureCompetition.SignedGluing.ExampleCubics

/-!
# Both limiting positions are simple and have nonzero denominator

SIGNED-GLUING.md §3 and FIVE-JOINT.md §4. Derive a single
coefficient neighborhood for either choice of limiting twenty.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

theorem reference_left (l m : ℝ) : SimpleAt (referencePanel l m) (-1) := by
  rw [referencePanel,example_panel]
  constructor
  · apply lt_of_lt_of_le (by norm_num : (1:ℝ)<8)
    apply le_abs.mpr
    left
    apply le_of_eq
    norm_num [slopeAt,slopeA,tri,arcRows]
  norm_num [denominator,arcRows]

theorem reference_right (l m : ℝ) : SimpleAt (referencePanel l m) 1 := by
  rw [referencePanel,example_panel]
  constructor
  · apply lt_of_lt_of_le (by norm_num : (1:ℝ)<8)
    apply le_abs.mpr
    right
    apply le_of_eq
    norm_num [slopeAt,slopeA,tri,arcRows]
  norm_num [denominator,arcRows]

theorem reference_two {l m : ℝ} (hp : 8*m-4*l ≠ 0) (hq : 3*l ≠ 2*m) :
    TwoRoots (referencePanel l m) := by
  refine ⟨by rwa [reference_fifth],?_,fun _ => reference_common hq,
    reference_left _ _,reference_right _ _⟩
  rw [referencePanel,example_panel]
  norm_num

theorem reference_detects {l m : ℝ} (hp : 8*m-4*l ≠ 0) (hq : 3*l ≠ 2*m) :
    ∃ K > (0:ℝ), ∃ r > (0:ℝ), Detects (examplePair (0,0,0,l,m)) K r :=
  pair_neighborhood (example_weak base_h 0 0 l m) base_h (base_guards l m)
    (a:=upperData 0 0) (b:=lowerData 0 l m) rfl rfl (reference_two hp hq)

end
end StructureCompetition.SignedGluing
