module

public import StructureCompetition.SignedGluing.LowCoordinates

/-!
# Two homogeneous tests for arbitrary square entries

SIGNED-GLUING.md §3. Use all six entries of the square. The
trilinear expression gives a division-free difference quotient of
the first cubic at nearby arguments.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def tri (a : Axes) (x y z : Six) :=
  x 0*(y 3*a.2.1-y 4*a.1)*(z 3*a.2.1-z 4*a.1)+
    (x 1*y 4-x 2*y 3)*(z 1*a.2.1-z 2*a.1)

def testA (a : Axes) (x : Six) := tri a x x x

def testB (a : Axes) (x : Six) :=
  (2*x 0*x 5-x 1*x 2)*(x 1*a.2.1-x 2*a.1)-
    2*a.2.2*x 0*(x 1*x 4-x 2*x 3)

def slopeA (a : Axes) (x y d : Six) :=
  tri a d x x+tri a y d x+tri a y y d

theorem testA_square (P : Prefix) (q : Quad) :
    testA (axes P) (rowsVector (sqRows P q)) = 0 := by
  simp [testA,tri,axes,rowsVector,sqRows,polar]
  ring

theorem testB_square (P : Prefix) (q : Quad) :
    testB (axes P) (rowsVector (sqRows P q)) = 0 := by
  simp [testB,axes,rowsVector,sqRows,polar]
  ring

theorem tangent_square (P : Prefix) (u v : Quad) :
    let x := rowsVector (sqRows P v)
    slopeA (axes P) x x (rowsVector (productRows P u v)) = 0 := by
  simp [slopeA,tri,axes,rowsVector,sqRows,productRows,polar]
  ring

theorem cubic_difference (a : Axes) (x y d : Six) (t : ℝ) (h : x-y=t • d) :
    testA a x-testA a y = t*slopeA a x y d := by
  rw [sub_eq_iff_eq_add.mp h]
  simp only [testA,tri,slopeA,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem cubic_scale (a : Axes) (x : Six) (t : ℝ) :
    testA a (t • x) = t^3*testA a x ∧ testB a (t • x) = t^3*testB a x := by
  simp only [testA,tri,testB,Pi.smul_apply,smul_eq_mul]
  constructor <;> ring

end
end StructureCompetition.SignedGluing
