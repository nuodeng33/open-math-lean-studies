module

public import StructureCompetition.SignedGluing.ExampleGuard

/-!
# The active cubic tests in the examples

SIGNED-GLUING.md §3 and FIVE-JOINT.md §4. Keep the coefficient of
the moving linear term in the first quintic. Both fixed positions are
its exact roots on the moving signed family.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

theorem example_primary (η r z l m t : ℝ) :
    primaryAt (examplePanel η r z l m) t =
      -4*(t^2-1) + 16*l*t*(t^2-1)^2 + 8*l*r*t*(t^2-1) +
        r*(2*l-1)*t*(4*(t^2-1)+2*r) := by
  rw [example_panel]
  simp [primaryAt,testA,tri,arcRows]
  ring

theorem example_positions (η r z m : ℝ) :
    primaryAt (examplePanel η r z (1/2) m) (-1) = 0 ∧
      primaryAt (examplePanel η r z (1/2) m) 1 = 0 := by
  norm_num [example_primary]

def referencePanel (l m : ℝ) := examplePanel 0 0 0 l m

theorem reference_secondary (l m t : ℝ) :
    secondaryAt (referencePanel l m) t = -2*(t^2-1) + (8*m-4*l)*t*(t^2-1)^2 := by
  rw [referencePanel,example_panel]
  simp [secondaryAt,testB,arcRows]
  ring

theorem reference_fifth (l m : ℝ) : fifth (referencePanel l m) = 8*m-4*l := by
  rw [referencePanel,example_panel]
  simp [fifth,slopeB,triB]
  ring

theorem reference_common {l m t : ℝ} (h : 3*l ≠ 2*m)
    (ha : primaryAt (referencePanel l m) t = 0) (hb : secondaryAt (referencePanel l m) t = 0) :
    t = -1 ∨ t = 1 := by
  rw [referencePanel,example_primary] at ha
  rw [reference_secondary] at hb
  have he : (3*l-2*m)*(t^2-1) = 0 := by
    linear_combination ((8*m-4*l)/16)*ha - l*hb
  have hh := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h))
  exact (sq_eq_one_iff.mp hh).symm

end
end StructureCompetition.SignedGluing
