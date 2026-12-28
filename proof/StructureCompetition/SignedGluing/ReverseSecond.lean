module

public import StructureCompetition.SignedGluing.Divided

/-!
# The quintic coefficient of the second cubic

SIGNED-GLUING.md §3 and FIVE-JOINT.md §4. Use the second test at
infinity so that the argument covers the opposite-sign example as well.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def triB (a : Axes) (x y z : Six) :=
  (2*x 0*y 5-x 1*y 2)*(z 1*a.2.1-z 2*a.1)-
    2*a.2.2*x 0*(y 1*z 4-y 2*z 3)

def slopeB (a : Axes) (x y d : Six) :=
  triB a d x x+triB a y d x+triB a y y d

def fifth (z : Panel) := slopeB z.1 z.2.2.2 z.2.2.2 z.2.2.1
def reversedB (z : Panel) (t : ℝ) :=
  slopeB z.1 (reverseRows z t) z.2.2.2 (z.2.2.1+t • z.2.1)

theorem tangent_B (P : Prefix) (u v : Quad) :
    let x := rowsVector (sqRows P v)
    slopeB (axes P) x x (rowsVector (productRows P u v)) = 0 := by
  simp [slopeB,triB,axes,rowsVector,sqRows,productRows,polar]
  ring

theorem slopeB_combine (a : Axes) (x : Six) (u v : Rows) (r s : ℝ) :
    slopeB a x x (rowsVector (u.combine v r s)) =
      r*slopeB a x x (rowsVector u)+s*slopeB a x x (rowsVector v) := by
  simp [slopeB,triB,rowsVector,Rows.combine]
  ring

theorem pure_fifth {P : Prefix} {a b : Coords} (hh : P.h ≠ 0)
    (h : LowMark P (frame P b)) : fifth (panel P a b) = 0 := by
  obtain ⟨u,hu⟩ := pure_rows hh h
  simp only [fifth,panel,hu,slopeB_combine,tangent_B]
  ring

theorem difference_B (a : Axes) (x y d : Six) (t : ℝ) (h : x-y=t • d) :
    testB a x-testB a y = t*slopeB a x y d := by
  rw [sub_eq_iff_eq_add.mp h]
  simp only [testB,triB,slopeB,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem reversedB_identity (z : Panel) (t : ℝ) :
    testB z.1 (reverseRows z t)-testB z.1 z.2.2.2 = t*reversedB z t := by
  apply difference_B
  funext j
  simp only [reverseRows,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

end
end StructureCompetition.SignedGluing
