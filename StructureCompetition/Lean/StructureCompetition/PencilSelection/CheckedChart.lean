module

public import StructureCompetition.PencilSelection.CheckedFrame

/-!
# Real meanings of the finite-root interval formulas

PENCIL-SELECTION.md §§1–2. Retain the ordinary six-coordinate rows as
stored inputs and take halves only when reading the projected vector.
This fixes the square normalization throughout.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

structure CheckedChart where
  r : CheckedScalar
  i : CheckedScalar
  j : CheckedScalar
  linear : CheckedRows
  base : CheckedRows

def CheckedChart.val (D : CheckedChart) : Chart :=
  ⟨D.r.val,(D.i.val,D.j.val),D.linear.val.entry,D.base.val.entry⟩

def checkedChart (z : InBox) : CheckedChart :=
  let P := checkedPrefix z
  let u := checkedOperand z 7
  let v := checkedOperand z 11
  let Y := u.plus v
  let Z := checkedCross z
  let M := checkedPolar P u v
  ⟨Z.b,Z.c,Z.d,(checkedPolar P Y Z).combine (checkedLowerRows z) 2 (-4),
    (checkedPolar P Y Y).combine M checkedOne (-4)⟩

def CheckedChart.p (D : CheckedChart) (t : CheckedScalar) :=
  D.base.p+t*D.linear.p+t.sq*checkedOne

def CheckedChart.bx (D : CheckedChart) (t : CheckedScalar) :=
  D.base.i/2+t*(D.linear.i/2)+t.sq*D.i

def CheckedChart.byCoord (D : CheckedChart) (t : CheckedScalar) :=
  D.base.j/2+t*(D.linear.j/2)+t.sq*D.j

def CheckedChart.det (D : CheckedChart) (t : CheckedScalar) :=
  D.bx t*D.j-D.byCoord t*D.i

def CheckedChart.mass (D : CheckedChart) (t : CheckedScalar) := D.bx t*D.byCoord t

def CheckedChart.alpha (D : CheckedChart) (P : CheckedPrefix) (t : CheckedScalar) :=
  -(D.mass t)*(D.bx t*(P.v/P.h)-D.byCoord t*(P.u/P.h))/D.det t

def CheckedChart.nu (D : CheckedChart) (P : CheckedPrefix) (t : CheckedScalar) :=
  -(D.mass t)*(D.i*(P.v/P.h)-D.j*(P.u/P.h))/D.det t

def CheckedChart.last (D : CheckedChart) (P : CheckedPrefix) (t : CheckedScalar) :=
  D.mass t-P.h/2*(D.nu P t).sq+P.h*D.r*D.alpha P t

theorem checkedChart_val (z : InBox) : (checkedChart z).val = seedChart z.val := rfl

variable (P : CheckedPrefix) (D : CheckedChart) (t : CheckedScalar)

theorem CheckedChart.p_val : (D.p t).val = (D.val.fiber P.val t.val).p := rfl

theorem CheckedChart.det_val : (D.det t).val = D.val.det P.val t.val := rfl

theorem CheckedChart.mass_val : (D.mass t).val = D.val.mass P.val t.val := rfl

theorem CheckedChart.alpha_val : (D.alpha P t).val = D.val.alpha P.val t.val := rfl

theorem CheckedChart.nu_val : (D.nu P t).val = D.val.nu P.val t.val := rfl

theorem CheckedChart.last_val : (D.last P t).val = D.val.j P.val t.val := rfl

end
end StructureCompetition.PencilSelection
