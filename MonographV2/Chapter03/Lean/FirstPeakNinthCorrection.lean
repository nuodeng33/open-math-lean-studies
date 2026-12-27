import SecondPoleLinkLowSlots

/-! Ninth axis with t unbounded and c/t² small.
The square of the independent linear displacement survives in slot ten.
This module records the exact polynomial identity and the ensuing two
residue computations separately from the valuation bounds. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Correction
open Polynomial OrderedB BRowBridge Semilinear
noncomputable section
set_option maxHeartbeats 1650000
set_option maxRecDepth 26000
variable {K : Type} [Field K]

theorem actual_ten {Y T : K[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hl : (lOf Y T).coeff 7=0) (h10 : (pOf Y T).coeff 10=0)
    (h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11)
    (t c s r : K) :
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let e := P.coeff 11
    let D := dFactor T W t c s r
    (Y%ₘD).coeff 10 = (Y%ₘT).coeff 10-t^2*L.coeff 6+2*c*s+r^2-W.coeff 2*s^2-
      s*(P.coeff 8-T.coeff 9*e)+r*W.coeff 2*e+
      t*(V.coeff 6*P.coeff 8-P.coeff 6+
        e*(T.coeff 7-W.coeff 1*V.coeff 6-T.coeff 10*V.coeff 5)) :=
  (SecondPole.three_low_slots hy ht hl h10 h9 t c s r).2.1

variable [CharZero K] {f p j z : K}

theorem revised_ten (hz : z= -8/3) (h10 : 0= -f+z^2) : f=64/9 := by
  rw [hz] at h10
  linear_combination h10

theorem revised_seven (hz : z= -8/3) (h10 : 0= -f+z^2)
    (h7 : 0= -8*f+p-j-2*z*f) : p-j=512/27 := by
  rw [hz,revised_ten hz h10] at h7
  linear_combination -h7

theorem contradiction (hz : z= -8/3) (h10 : 0= -f+z^2)
    (h7 : 0= -8*f+p-j-2*z*f) (hj : j= -20-p/2) (hp : p=0 ∨ p= -40) : False := by
  have e := revised_seven hz h10 h7
  rw [hj] at e
  rcases hp with rfl|rfl <;> norm_num at e

#print axioms actual_ten
#print axioms revised_ten
#print axioms revised_seven
#print axioms contradiction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Correction
