module

public import StructureCompetition.SignedGluing.ReferenceRoots

/-!
# Smooth dependence of the explicit polynomial readouts

SIGNED-GLUING.md §3 and FIVE-JOINT.md §4. Retain all low rows and
the octic in the two-point tests.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def highAt (x : Params) := exampleF x.1 x.2.1 x.2.2.1
def lowAt (x : Params) := exampleG x.1 x.2.1 x.2.2.2.1 x.2.2.2.2
def sampleAtPosition (t : ℝ) (x : Params) :=
  packed (highAt x+C t*lowAt x) (examplePrefix x.1).H

theorem example_smooth (x : Params) : SmoothPrefix x (fun z => examplePrefix z.1) := by
  refine ⟨contDiffAt_const,contDiffAt_const,contDiffAt_const,contDiffAt_const,
    contDiffAt_const,?_,contDiffAt_const,contDiffAt_const⟩
  exact contDiffAt_const.add contDiffAt_fst

theorem example_high (x : Params) : SmoothRows x highAt := by
  have hp := example_smooth x
  have hr : ContDiffAt ℝ 1 (fun y : Params => rowsVector (upperRows y.2.1 y.2.2.1)) x := by
    unfold upperRows
    apply smooth_six <;> fun_prop
  have he : highAt = fun y => (examplePrefix y.1).T^2+
      (examplePrefix y.1).rows (upperRows y.2.1 y.2.2.1) := funext fun _ => upper_exact _ _ _
  rw [he]
  have hx := hp.rows hr
  simp only [rows_vector] at hx
  exact hp.top.square.add hx

theorem example_low (x : Params) : SmoothRows x lowAt := by
  have hp := example_smooth x
  have hr : ContDiffAt ℝ 1 (fun y : Params => rowsVector (lowerRows y.2.1 y.2.2.2.1 y.2.2.2.2)) x := by
    unfold lowerRows
    apply smooth_six <;> fun_prop
  have he : lowAt = fun y => (examplePrefix y.1).T*((examplePrefix y.1).H+X^2-X)+
      (examplePrefix y.1).rows (lowerRows y.2.1 y.2.2.2.1 y.2.2.2.2) :=
    funext fun _ => lower_exact _ _ _ _
  rw [he]
  have hx := hp.rows hr
  simp only [rows_vector] at hx
  exact (hp.top.mul ((hp.oct.add (const_rows x (X^2))).sub (const_rows x X))).add hx

theorem example_continuous : Continuous examplePair :=
  continuous_iff_continuousAt.mpr (fun x =>
    ((example_high x).vector.prodMk (example_low x).vector).continuousAt)

theorem sample_smooth (t : ℝ) (x : Params) : ContDiffAt ℝ 1 (sampleAtPosition t) x :=
  ((example_high x).add ((example_low x).scale contDiffAt_const)).vector.prodMk
    (example_smooth x).oct.vector

end
end StructureCompetition.SignedGluing
