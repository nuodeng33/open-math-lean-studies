module

public import StructureCompetition.PencilSelection.CubicDerivative

/-!
# Certified intervals for the cubic repair equation

ONE-DIRECTION.md §2. Half-coordinate tests for the roots, derivative
and signed corrections. Each interval expression evaluates to the
actual quantity along the entire box of normalized parameters.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

structure CheckedEntry where
  p : CheckedScalar
  i : CheckedScalar
  j : CheckedScalar
  x : CheckedScalar
  y : CheckedScalar
  w : CheckedScalar

def CheckedEntry.val (E : CheckedEntry) : Entry :=
  ⟨E.p.val,(E.i.val,E.j.val),(E.x.val,E.y.val),E.w.val⟩

def CheckedChart.topX (D : CheckedChart) (P : CheckedPrefix) := D.r*D.i-D.r.sq/2*P.u
def CheckedChart.topY (D : CheckedChart) (P : CheckedPrefix) := D.r*D.j-D.r.sq/2*P.v
def CheckedChart.topW (D : CheckedChart) (P : CheckedPrefix) := D.i*D.j-P.h/2*D.r.sq

def CheckedChart.atCubic (D : CheckedChart) (P : CheckedPrefix) (t : CheckedScalar) :
    CheckedEntry :=
  ⟨D.p t,D.bx t,D.byCoord t,
    D.base.x/2+t*(D.linear.x/2)+t.sq*D.topX P,
    D.base.y/2+t*(D.linear.y/2)+t.sq*D.topY P,
    D.base.z/2+t*(D.linear.z/2)+t.sq*D.topW P⟩

def CheckedChart.velocity (D : CheckedChart) (P : CheckedPrefix) (t : CheckedScalar) :
    CheckedEntry :=
  ⟨D.linear.p+2*t*checkedOne,D.linear.i/2+2*t*D.i,D.linear.j/2+2*t*D.j,
    D.linear.x/2+2*t*D.topX P,D.linear.y/2+2*t*D.topY P,D.linear.z/2+2*t*D.topW P⟩

def CheckedEntry.sep (E : CheckedEntry) (P : CheckedPrefix) := E.i*P.v-E.j*P.u
def CheckedEntry.num (E : CheckedEntry) (P : CheckedPrefix) := E.x*P.v-E.y*P.u
def CheckedEntry.cubic (E : CheckedEntry) (P : CheckedPrefix) :=
  E.p*(E.num P).sq+2*(E.i*E.y-E.j*E.x)*E.sep P
def CheckedEntry.slope (E H : CheckedEntry) (P : CheckedPrefix) :=
  H.p*(E.num P).sq+E.p*(2*E.num P*H.num P)+
    2*((H.i*E.y-H.j*E.x)+(E.i*H.y-E.j*H.x))*E.sep P+
    2*(E.i*E.y-E.j*E.x)*H.sep P
def CheckedEntry.correction (E : CheckedEntry) (P : CheckedPrefix) :=
  (E.w-E.i*E.j/E.p+P.h/2*E.p*(E.num P/E.sep P).sq)/2

variable (D : CheckedChart) (P : CheckedPrefix) (t : CheckedScalar)

theorem CheckedChart.atCubic_val : (D.atCubic P t).val = D.val.fiber P.val t.val := rfl
theorem CheckedChart.velocity_val : (D.velocity P t).val = D.val.velocity P.val t.val := rfl

theorem CheckedChart.cubic_val :
    ((D.atCubic P t).cubic P).val = (D.val.fiber P.val t.val).cubic P.val := rfl

theorem CheckedChart.slope_val :
    ((D.atCubic P t).slope (D.velocity P t) P).val =
      (D.val.fiber P.val t.val).cubicSlope (D.val.velocity P.val t.val) P.val := rfl

theorem CheckedChart.correction_val :
    ((D.atCubic P t).correction P).val =
      (D.val.fiber P.val t.val).correction P.val := rfl

end
end StructureCompetition.PencilSelection
