import FirstPeakNinthLow
import FirstPeakCorner
import FirstPeakPoleRows
import FirstPeakNineBezout

/-! Exclude a ninth-axis constant pole once the unshifted eleventh slot vanishes. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000

open MF25.ReflectionSixthPacket Source
namespace Head
variable {K : Type} [Field K] [CharZero K]

theorem ninth_no_corner (w : RowInput K) (ha : w.a=0) (hb : w.b=1)
    (h : PoleRows w) (ho : corner w=0) : False := by
  obtain ⟨_,_,n,l6,l5,low⟩ := h
  have j := (main w 0).2.1
  have e := (main w 0).2.2
  rw [n,ha,hb] at e
  have d : w.d=w.f*w.g/60 := by linear_combination -e/40
  obtain ⟨_,_,k,l⟩ := edges w 0
  have l3 : (trial ((X:K[X])^32) w 0).L.coeff 3=3*w.f-20 := by
    change (trial ((X:K[X])^32) w 0).L.coeff 3-
      (trial (X^32) w 0).W.coeff 2*w.g-(trial (X^32) w 0).W.coeff 1*w.f=_ at j
    rw [k,l,ha,hb] at j
    linear_combination j
  have q6 := low 6 (by decide)
  have q5 := low 5 (by decide)
  have q3 := low 3 (by decide)
  rw [l6,add_sub_right_comm,ninth_p6 w ha hb d] at q6
  rw [l5,add_sub_right_comm,ninth_p5 w ha hb d] at q5
  rw [l3,add_sub_right_comm,ninth_p3 w ha hb d] at q3
  have z := ninth_corner w ha hb d
  rw [ho,mul_zero] at z
  exact nine_bezout w.f w.g w.t q6 q5 q3 z.symm

#print axioms ninth_no_corner
end Head
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
