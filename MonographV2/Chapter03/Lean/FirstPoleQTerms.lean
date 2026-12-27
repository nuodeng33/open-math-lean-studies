import FirstPoleColumns
import SecondOriginalCorrectedShift
import SecondPoleLinkCoordinates
import SecondFiniteReciprocalLeading

/-! The same cubic applies in degrees six, five and three.
In particular the two free displacements still occur in degree three. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 19500

variable {K : Type} [Field K] [CharZero K]

def shiftLin (s r : K) (U : K[X]) (j : ℕ) :=
  if j=6 then s else if j=5 then r else s*U.coeff 1+r*U.coeff 2

theorem cubic_shift {Y : K[X]} (hy : Centered Y 32) (w : RowInput K)
    (j : ℕ) (hj : j=6 ∨ j=5 ∨ j=3) :
    let T := sectionT Y w
    let V := vOf Y T
    let U := wbar V (wOf Y T)
    let P := pOf Y T
    let L := lOf Y T
    let z := {w with t:=0,c:=0,s:=0,r:=0,u:=0}
    (secS Y w).coeff j = (secS Y z).coeff j+
        (L.coeff j-(if j=3 then P.coeff 11 else 0))*w.u-
        w.x*shiftLin w.s w.r U j := by
  let z := {w with t:=0,c:=0,s:=0,r:=0,u:=0}
  have ok := sectionT_ok hy w
  have h := actual_second_corrected_shift hy w
  have he := SecondPole.erase_t hy w j (by omega)
  dsimp only
  rw [show (secS Y z).coeff j=_ from he.symm]
  rcases hj with rfl|rfl|rfl
  · rw [ok.L6,ite_eq_right (by decide),sub_zero,shiftLin,ite_eq_left rfl]
    exact h.1
  · rw [ok.L5,ite_eq_right (by decide),sub_zero,shiftLin,ite_eq_right (by decide),ite_eq_left rfl]
    exact h.2.1
  · rw [ok.P11,ite_eq_left rfl,shiftLin,ite_eq_right (by decide),ite_eq_right (by decide)]
    exact h.2.2.2

theorem cubic_raw (z : AffineB.Labels K) (j : ℕ) (hj : j=6 ∨ j=5 ∨ j=3) :
    let Y := AffineB.F z
    let w := origInput z
    let T := sectionT Y w
    let Q := Y/ₘT
    let V := vOf Y T
    let U := wbar V (wOf Y T)
    let P := pOf Y T
    let L := lOf Y T
    0=(shiftR0 Q V).coeff j+w.x*(shiftR1 Q V U).coeff j+
      w.x^2*(shiftR2 Q V U).coeff j+w.x^3*(shiftR3 Q V U).coeff j+
      (L.coeff j-(if j=3 then P.coeff 11 else 0))*w.u-w.x*shiftLin w.s w.r U j := by
  let Y := AffineB.F z
  let w := origInput z
  have hy : Centered Y 32 := AffineB.F_top _
  have hz : (secS Y w).coeff j=0 := by
    rcases hj with rfl|rfl|rfl
    · exact congrFun (original_rows z) 1
    · exact congrFun (original_rows z) 2
    · exact congrFun (original_rows z) 3
  have hs := cubic_shift hy w j hj
  rw [hz] at hs
  let zeroRow := {w with t:=0,c:=0,s:=0,r:=0,u:=0}
  let T := sectionT Y w
  let Q := Y/ₘT
  let V := vOf Y T
  let U := wbar V (wOf Y T)
  have ht : Centered T 12 := section_center Y w
  have hQ : Centered Q 20 := div_centered hy ht (by decide) (by decide)
  have hv : Centered V 8 := v_top hy ht
  have hu : Centered U 4 := wbar_top _ _
  have hq : secQuot Y zeroRow=Q := by
    change Y/ₘ(T+C 0*wOf Y T+C 0*X^2+C 0*X+C 0)=Y/ₘT
    simp only [map_zero,zero_mul,add_zero]
  have hc : secC Y zeroRow=V-C w.x*U := by
    change V-(C w.x*U+C 0)=V-C w.x*U
    rw [map_zero,add_zero]
  dsimp only at hs
  rw [secS,hq,hc,variable_octic_high hQ.degree.le hv hu w.x j (by omega)] at hs
  exact hs

#print axioms cubic_shift
#print axioms cubic_raw
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
