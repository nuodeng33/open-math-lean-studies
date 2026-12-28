module

public import StructureCompetition.SevenMarks.Count

/-! SEVEN-MARK-BOUND-CHECK. The finite chart and the divided reciprocal chart. -/
@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

abbrev Point := ℝ × Four
abbrev Layers := Six × Six

def side (m : Marking) : Bool := m.1.isNone
def loc (m : Marking) : Point := (m.1.getD 0,quadVector m.2)

def leftWeight (b : Bool) (x : Point) := if b then x.1 else 1
def rightWeight (b : Bool) (x : Point) := if b then 1 else x.1

def position (b : Bool) (x : Point) : Option ℝ :=
  if b then (if x.1 = 0 then none else some x.1⁻¹) else some x.1

def incidence (s : Axes) (W : Quad) (b : Bool) (x : Point) : Six :=
  if b then tangent s W (readQuad x.2) + x.1 • Q s (readQuad x.2)
  else Q s (readQuad x.2) - x.1^2 • Q s W

def Curve.levels (y : Curve) : Layers := (y.base,y.step)

def pairEval (b : Bool) (x : Point) (t : Layers) : Six :=
  leftWeight b x • t.1 + rightWeight b x • t.2

def Curve.defect (y : Curve) (b : Bool) (x : Point) :=
  incidence y.axes y.W b x - pairEval b x y.levels

def separation (b c : Bool) (x z : Point) :=
  leftWeight b x * rightWeight c z - leftWeight c z * rightWeight b x

theorem position_loc (m : Marking) : position (side m) (loc m) = m.1 := by
  rcases m with ⟨_|t,z⟩ <;> simp [position,side,loc]

theorem separate_centers {m n : Marking} (h : m.1 ≠ n.1) :
    separation (side m) (side n) (loc m) (loc n) ≠ 0 := by
  rcases m with ⟨_|t,z⟩ <;> rcases n with ⟨_|u,w⟩ <;>
    simp [separation,leftWeight,rightWeight,side,loc,sub_ne_zero] at h ⊢
  exact Ne.symm h

theorem Curve.at_center {y : Curve} {m : Marking} (h : m ∈ y.markings) :
    y.defect (side m) (loc m) = 0 := by
  rcases m with ⟨_|t,z⟩
  · change y.step = tangent y.axes y.W z at h
    simp [side,loc,Curve.defect,incidence,pairEval,Curve.levels,leftWeight,rightWeight,
      quad_vector,h]
  change y.atRow t = Q y.axes z ∧ oriented z at h
  simp [side,loc,Curve.defect,incidence,pairEval,Curve.levels,leftWeight,rightWeight,
    quad_vector,←h.1,Curve.atRow,arcRows,Curve.panel]

end
end StructureCompetition.SevenMarks
