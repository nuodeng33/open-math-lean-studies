module

public import StructureCompetition.SignedGluing.PairNeighborhood

/-!
# The common polynomial family for both sharpness examples

SIGNED-GLUING.md §3 and FIVE-JOINT.md §4. Use the same centered
octic and quartic axes. Vary the three low coordinates of the twenty
without changing its eleven highest drops at the limit.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def examplePrefix (η : ℝ) : Prefix := ⟨0,0,1,1,0,1/2+η,0,0⟩

def upperRows (r z : ℝ) : Rows :=
  ⟨(1-r)/4,(1-r)/4,(r-3)/4,-1/4,1/4,(z-2)/4⟩

def lowerRows (r l m : ℝ) : Rows := ⟨0,-r/8,-r/8,-l/4,-l/4,-m/4⟩

def diagonal : Quad := ⟨1,0,1,-1⟩
def upperData (r z : ℝ) : Coords := (0,rowsVector (upperRows r z),0)
def lowerData (r l m : ℝ) : Coords := (quadVector diagonal,rowsVector (lowerRows r l m),0)

def exampleF (η r z : ℝ) := assembly (examplePrefix η) (upperData r z)
def exampleG (η r l m : ℝ) := frame (examplePrefix η) (lowerData r l m)

abbrev Params := ℝ × ℝ × ℝ × ℝ × ℝ

def examplePair (x : Params) :=
  packed (exampleF x.1 x.2.1 x.2.2.1) (exampleG x.1 x.2.1 x.2.2.2.1 x.2.2.2.2)

def examplePanel (η r z l m : ℝ) :=
  panel (examplePrefix η) (upperData r z) (lowerData r l m)

theorem example_h (η : ℝ) : (examplePrefix η).h = 1/2+η := by
  simp [Prefix.h,examplePrefix]

theorem example_eta (η : ℝ) : residue (examplePrefix η) = η := by
  rw [residue_rows]
  simp only [examplePrefix]
  ring

theorem old_zero (P : Prefix) : oldValue P 0 = 0 := by simp [oldValue]

theorem upper_exact (η r z : ℝ) :
    exampleF η r z = (examplePrefix η).T^2+(examplePrefix η).rows (upperRows r z) := by
  simp [exampleF,assembly,upperData,quotientValue,old_zero,readQuad,Prefix.operand,rows_vector]

theorem lower_exact (η r l m : ℝ) :
    exampleG η r l m = (examplePrefix η).T*((examplePrefix η).H+X^2-X)+
      (examplePrefix η).rows (lowerRows r l m) := by
  simp only [exampleG,frame,lowerData,quad_vector,diagonal,Prefix.operand,rows_vector,old_zero,
    map_one,map_zero,map_neg]
  ring

theorem example_panel (η r z l m : ℝ) :
    examplePanel η r z l m = ((1,1,1/2+η),![r-1,r-1,3-r,1,-1,2-z],
      ![0,r/2,r/2,l,l,m],![1,2,-2,0,0,-2]) := by
  simp [examplePanel,panel,upperData,lowerData,readSquare,squareTest,productRows,axes,
    sqRows,polar,diagonal,upperRows,lowerRows,Rows.combine,Prefix.u,Prefix.v,
    examplePrefix,Prefix.h,rowsVector,readQuad,readRows,quadVector]
  ring_nf
  simp

end
end StructureCompetition.SignedGluing
