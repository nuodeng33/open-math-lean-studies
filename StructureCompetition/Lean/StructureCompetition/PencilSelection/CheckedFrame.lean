module

public import StructureCompetition.PencilSelection.CheckedPrefix

/-!
# Enclosures for the pencil coordinates

ONE-DIRECTION.md §2. Read the upper operands and both short lower
polynomials. The coordinate transformation is identical to the exact
algebraic reading proved before the interval calculation.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

structure CheckedQuad where
  a : CheckedScalar
  b : CheckedScalar
  c : CheckedScalar
  d : CheckedScalar

structure CheckedRows where
  p : CheckedScalar
  i : CheckedScalar
  j : CheckedScalar
  x : CheckedScalar
  y : CheckedScalar
  z : CheckedScalar

def CheckedQuad.val (a : CheckedQuad) : Quad := ⟨a.a.val,a.b.val,a.c.val,a.d.val⟩

def CheckedRows.val (a : CheckedRows) : Rows :=
  ⟨a.p.val,a.i.val,a.j.val,a.x.val,a.y.val,a.z.val⟩

def checkedOperand (z : InBox) (j : ℕ) : CheckedQuad :=
  let v := checkedSlot z
  let P := checkedPrefix z
  ⟨v j,v (j+1),v (j+2)-v (j+1)*P.d,v (j+3)-v (j+1)*P.e⟩

def CheckedQuad.plus (u v : CheckedQuad) : CheckedQuad :=
  ⟨u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d⟩

def checkedPolar (P : CheckedPrefix) (u v : CheckedQuad) : CheckedRows :=
  ⟨u.a*v.a,u.a*v.c+v.a*u.c,u.a*v.d+v.a*u.d,
    u.b*v.c+v.b*u.c-P.u*u.b*v.b,u.b*v.d+v.b*u.d-P.v*u.b*v.b,
    u.c*v.d+v.c*u.d-P.h*u.b*v.b⟩

def CheckedRows.combine (m n : CheckedRows) (a b : CheckedScalar) : CheckedRows :=
  ⟨a*m.p+b*n.p,a*m.i+b*n.i,a*m.j+b*n.j,a*m.x+b*n.x,a*m.y+b*n.y,a*m.z+b*n.z⟩

def checkedRatio (z : InBox) : CheckedScalar :=
  let v := checkedSlot z
  let P := checkedPrefix z
  (-(v 19-v 16*P.e-v 17*P.d)/P.h)

def checkedCross (z : InBox) : CheckedQuad :=
  let v := checkedSlot z
  let P := checkedPrefix z
  let r := checkedRatio z
  ⟨checkedOne,r,v 16+r*P.u,v 17+r*P.v⟩

def checkedLowerRows (z : InBox) : CheckedRows :=
  let v := checkedSlot z
  let P := checkedPrefix z
  let r := checkedRatio z
  let a := v 18-v 16*P.d
  ⟨v 15-r,v 20-v 17*P.e-a*P.d-r*P.drop2,v 21-a*P.e-r*P.drop1,
    v 23,v 24,v 26-v 23*P.e-v 24*P.d⟩

theorem checkedOperand_val (z : InBox) (i : ℕ) : (checkedOperand z i).val = seedOperand z.val i := rfl

theorem CheckedQuad.plus_val (u v : CheckedQuad) :
    (u.plus v).val = addQuad u.val v.val := rfl

theorem checkedPolar_val (P : CheckedPrefix) (u v : CheckedQuad) :
    (checkedPolar P u v).val = productRows P.val u.val v.val := rfl

theorem CheckedRows.combine_val (m n : CheckedRows) (a b : CheckedScalar) :
    (m.combine n a b).val = m.val.combine n.val a.val b.val := rfl

theorem checkedCross_val (z : InBox) :
    (checkedCross z).val = (seedShort z.val 16).cross (seedPrefix z.val) := rfl

theorem checkedLowerRows_val (z : InBox) : (checkedLowerRows z).val =
    pencilRows (seedPrefix z.val) (seedShort z.val 16) (seedShort z.val 23) (slot 15 z.val) := rfl

end
end StructureCompetition.PencilSelection
