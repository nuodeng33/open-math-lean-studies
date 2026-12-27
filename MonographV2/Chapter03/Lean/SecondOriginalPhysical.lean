import SecondOriginalHighQuadratic
import SecondOriginalCorrectedShift

/-! Eliminate a quadratic displacement in the original system.
This identity remains valid in the unlocalized quotient, so it can
be applied to both directions without inverting the displacement. -/
namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB
noncomputable section
variable {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000

def shiftedConstraint (Y : R[X]) (w : RowInput R) :=
  8*(secS Y w).coeff 3 - Y.coeff 29*(secS Y w).coeff 6 -
    Y.coeff 30*(secS Y w).coeff 5

def shiftedSlope (Y : R[X]) (w : RowInput R) :=
  8*((lOf Y (sectionT Y w)).coeff 3 - w.x*hOf Y (sectionT Y w)) -
    Y.coeff 29*w.f - Y.coeff 30*w.g

theorem physical_sum {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) :
    let z := {w with c:=0,s:=0,r:=0,u:=0}
    let a := 8*w.a-3*Y.coeff 30
    let b := 8*w.b-3*Y.coeff 29
    shiftedConstraint Y w + 5*b*(secS Y w).coeff 6 =
      shiftedConstraint Y z + 5*b*(secS Y z).coeff 6 +
        5*w.x*a*w.r + (shiftedSlope Y w+5*b*w.f)*w.u := by
  let z := {w with c:=0,s:=0,r:=0,u:=0}
  let a := 8*w.a-3*Y.coeff 30
  let b := 8*w.b-3*Y.coeff 29
  have hs := actual_second_corrected_shift hy w
  have h3 : shiftedConstraint Y w =
      shiftedConstraint Y z + shiftedSlope Y w*w.u + 5*w.x*(a*w.r+b*w.s) := hs.2.2.1
  have h6 : (secS Y w).coeff 6=(secS Y z).coeff 6+w.f*w.u-w.x*w.s := hs.1
  change shiftedConstraint Y w + 5*b*(secS Y w).coeff 6 =
      shiftedConstraint Y z + 5*b*(secS Y z).coeff 6 +
        5*w.x*a*w.r + (shiftedSlope Y w+5*b*w.f)*w.u
  rw [h3,h6]
  ring

theorem physical_elimination {Y : R[X]} (hy : Centered Y 32) (w : RowInput R)
    (hf : AffineB.F (recover Y w) = Y) :
    let z := {w with c:=0,s:=0,r:=0,u:=0}
    let a := 8*w.a-3*Y.coeff 30
    let b := 8*w.b-3*Y.coeff 29
    shiftedConstraint Y z + 5*b*(secS Y z).coeff 6 +
        5*w.x*a*w.r + (shiftedSlope Y w+5*b*w.f)*w.u = 0 := by
  have h := (rows_zero_iff hy w).2 hf
  have r6 : (secS Y w).coeff 6=0 := congrFun h 1
  have r5 : (secS Y w).coeff 5=0 := congrFun h 2
  have r3 : (secS Y w).coeff 3=0 := congrFun h 3
  dsimp only
  rw [←physical_sum hy w,shiftedConstraint,r6,r5,r3]
  ring

#print axioms physical_sum
#print axioms physical_elimination
end
end MultiplicationBudget.BRowBridge
