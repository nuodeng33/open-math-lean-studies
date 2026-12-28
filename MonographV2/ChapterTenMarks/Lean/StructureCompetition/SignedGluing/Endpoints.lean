module

public import StructureCompetition.SignedGluing.ExampleBox

/-!
# The two exact six-row values and individual square realizations

SIGNED-GLUING.md (6). Interpolation leaves both first cubic roots
fixed. Each endpoint becomes a true square after changing at most one
octic coefficient.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def leftSix (r a : ℝ) : Six :=
  ![r,1+r/2,1-3*r/2,1/2,-3/2,-1/2-(3/8+a)*r]

def rightSix (r b : ℝ) : Six :=
  ![r,1+3*r/2,1-r/2,3/2,-1/2,1/2-(3/8+b)*r]

def movedPanel (r a b c : ℝ) :=
  examplePanel (c*r^2) r (displacement r a b) (1/2) (tilt r a b)

theorem left_six (r a b c : ℝ) :
    arcRows (movedPanel r a b c) (-1) = leftSix r a := by
  rw [movedPanel,example_panel]
  funext i
  fin_cases i <;> simp [arcRows,leftSix,displacement,tilt] <;> ring

theorem right_six (r a b c : ℝ) :
    arcRows (movedPanel r a b c) 1 = rightSix r b := by
  rw [movedPanel,example_panel]
  funext i
  fin_cases i <;> simp [arcRows,rightSix,displacement,tilt] <;> ring

theorem left_real {r : ℝ} (hr : 0 < r) (a : ℝ) :
    ∃ q, leftSix r a = rowsVector (sqRows (examplePrefix (a*r^2)) q) := by
  obtain ⟨q,hq⟩ := realize_chart (examplePrefix (a*r^2)) 1 (1/2) (-3/2) hr
  refine ⟨q,?_⟩
  rw [hq]
  funext i
  fin_cases i <;> simp [chartRows,residue_rows,leftSix,rowsVector,examplePrefix,
    Prefix.u,Prefix.v] <;> field_simp <;> ring

theorem right_real {r : ℝ} (hr : 0 < r) (b : ℝ) :
    ∃ q, rightSix r b = rowsVector (sqRows (examplePrefix (b*r^2)) q) := by
  obtain ⟨q,hq⟩ := realize_chart (examplePrefix (b*r^2)) 1 (3/2) (-1/2) hr
  refine ⟨q,?_⟩
  rw [hq]
  funext i
  fin_cases i <;> simp [chartRows,residue_rows,rightSix,rowsVector,examplePrefix,
    Prefix.u,Prefix.v] <;> field_simp <;> ring

end
end StructureCompetition.SignedGluing
