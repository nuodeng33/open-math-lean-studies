import SecondFiniteHighReciprocalGrade
import SecondOriginalHighQuadratic

namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1000000
variable {R:Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]

/-- The actual mixed high remainder coefficient of one reciprocal cubic.
This is exactly the printed E3 correction, multiplied by eight. -/
def finiteMixedCoeff (Y P:R[X]):R:=8*P.coeff 3-Y.coeff 29*P.coeff 6-Y.coeff 30*P.coeff 5

/-- All three real high equations imply the actual mixed cubic, with the
true J8 term and original displacement, without any chart specialization. -/
theorem finiteHighMixed_actual {Y:R[X]} (hy:Centered Y 32) (w:RowInput R)
    (h6:(secS Y w).coeff 6=0) (h5:(secS Y w).coeff 5=0) (h3:(secS Y w).coeff 3=0):
    let e:=w.x*hOf Y (sectionT Y {w with x:=0})
    let Q:=finiteHighQ Y w e
    let V:=finiteHighV Y w e
    let U:=finiteHighU Y w e
    let a8:=8*w.a-3*Y.coeff 30
    let b8:=8*w.b-3*Y.coeff 29
    let W:=wOf Y (sectionT Y {w with x:=0})
    let h1:=(lOf Y (sectionT Y {w with x:=0})).coeff 3-W.coeff 2*w.g-W.coeff 1*w.f
    let H:=120*w.a*w.b-45*(w.a*Y.coeff 29+w.b*Y.coeff 30)+16*Y.coeff 30*Y.coeff 29+Y.coeff 27
    finiteMixedCoeff Y (shiftR0 Q V)+w.x*finiteMixedCoeff Y (shiftR1 Q V U)+
      w.x^2*finiteMixedCoeff Y (shiftR2 Q V U)+w.x^3*finiteMixedCoeff Y (shiftR3 Q V U)+
      (8*h1+3*(a8*w.g+b8*w.f)-4*w.x*H)*w.u+5*w.x*(a8*w.r+b8*w.s)=0:=by
  dsimp only
  have hC:=(actual_second_corrected_shift hy w).2.2.1
  have hJ:=(actual_second_high_quadratic hy w).2
  rw [h6,h5,h3,hJ] at hC
  have R6:=finiteHighReciprocal_actual hy w 6 (by decide)
  have R5:=finiteHighReciprocal_actual hy w 5 (by decide)
  have R3:=finiteHighReciprocal_actual hy w 3 (by decide)
  dsimp only at R6 R5 R3
  rw [R6,R5,R3] at hC
  unfold finiteMixedCoeff
  linear_combination -hC

omit [Nontrivial R] in
/-- Its coefficient is a genuine double-direction grade, not an
independently bounded chart coefficient. -/
theorem finiteMixedCoeff_good (g:Grade R) (rat0:∀ r:ℚ,g.pure 0 (algebraMap ℚ R r))
    {Y P:R[X]} (hY:g.Good Y) (hP:g.Good P):g.pure 3 (finiteMixedCoeff Y P):=by
  have h8:g.pure 0 (8:R):=by
    rw [←map_ofNat (algebraMap ℚ R) 8]
    exact rat0 8
  have h29:g.pure 1 (Y.coeff 29):=g.period (by decide) (hY 29)
  have h30:g.pure 2 (Y.coeff 30):=g.period (by decide) (hY 30)
  have h6:g.pure 2 (P.coeff 6):=g.period (by decide) (hP 6)
  have h5:g.pure 1 (P.coeff 5):=g.period (by decide) (hP 5)
  have hmul0:g.pure 3 (8*P.coeff 3):=g.mul (i:=0) (j:=3) h8 (hP 3)
  have hmul1:g.pure 3 (Y.coeff 29*P.coeff 6):=g.mul (i:=1) (j:=2) h29 h6
  have hmul2:g.pure 3 (Y.coeff 30*P.coeff 5):=g.mul (i:=2) (j:=1) h30 h5
  unfold finiteMixedCoeff
  simpa only [sub_eq_add_neg] using g.add (g.add hmul0 (g.neg hmul1)) (g.neg hmul2)

#print axioms finiteHighMixed_actual
#print axioms finiteMixedCoeff_good
end
end MultiplicationBudget.BRowBridge
