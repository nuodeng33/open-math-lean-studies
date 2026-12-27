import SecondPoleLinkShiftFold
import SecondPoleLinkShiftArgs
import SecondFiniteBiChartScalarModel

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.PencilTwist MultiplicationBudget.Ch3Shift
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 26000
variable {E : Type} [Field E] [CharZero E]

open MultiplicationBudget.StagesB

/-- Fill the remaining unmarked positions from the same translated target.
The variables outside the 41-coordinate chart do not enter this evaluation. -/
def dispFill (z : Fin 31→E) (u : Fin 10→E) : ℕ→E
  | 0 => u 0
  | 1 => u 1
  | 2 => u 2
  | 3 => u 3
  | 4 => u 4
  | 5 => u 5
  | 6 => u 6
  | 7 => u 7
  | 8 => u 8
  | 9 => u 9
  | 21 => z 1
  | 22 => z 2
  | 23 => z 3
  | 26 => z 6
  | _ => 0

def dispArgs (y : Fin 31→E) (d : E) (u : Fin 10→E) :=
  shiftArgs (shiftLabels y d) (dispFill (shiftLabels y d) u)

omit [CharZero E] in
theorem disp_key_transport (x z : ℕ→E) (h : ∀ i, i<41→x i=z i) :
    ∀ n i m, i+n≤41→evalMKey x n i m=evalMKey z n i m
  | 0,_,_,_ => rfl
  | n+1,i,m,hi => by
    rw [evalMKey,evalMKey,h i (by omega),disp_key_transport x z h n (i+1) (m/64) (by omega)]

theorem disp_transport (x z : ℕ→E) (h : ∀ i, i<41→x i=z i) :
    ∀ p : RP, evalR 41 x p=evalR 41 z p
  | [] => rfl
  | (m,c)::p => by
    rw [evalR,evalR,disp_key_transport x z h 41 0 m (by decide),disp_transport x z h p]

theorem disp_match (y Y : Fin 31→E) (d : E) (u w : Fin 10→E)
    (hy : y 29≠0) (hc : shiftCubic (y 28) (y 24) (y 20) (y 29) (y 25) (y 21) (y 17) d=0)
    (hY : ∀ j : Fin 31, Y j=(u 8)^(dst₂ j%2)*y j/(shiftRatio y)^(j.val%2))
    (ha : w 0-algebraMap ℚ E (3/8)*Y 30=u 0)
    (hb : w 1-algebraMap ℚ E (3/8)*Y 29= -1)
    (hd : w 2=d) (hf : w 3=u 2) (hg : w 4=0)
    (ht : w 5=u 5) (hc' : w 6=u 7) (hs : w 7=0) (hr : w 8=0) (he : w 9=0) :
    ∀ p : RP, evalR 41 (biChartAssignment Y w 0 0) p=
      evalR 41 (dispSubstitute (dispArgs y d u)) p := by
  have hρ : shiftRatio y≠0 := div_ne_zero hy (by norm_num)
  have h29 : Y 29=24 := by
    rw [hY,show dst₂ (29:Fin 31)%2=0 by decide,show (29:Fin 31).val%2=1 by decide,
      pow_zero,pow_one,one_mul]
    exact (div_eq_iff hρ).mpr (by unfold shiftRatio;ring)
  apply disp_transport
  intro i hi
  interval_cases i
  · change w 0-algebraMap ℚ E (3/8)*Y 30=algebraMap ℚ E (1)*(u 8)^0*(u 0)^1
    rw [ha]
    norm_num
  · change w 1-algebraMap ℚ E (3/8)*Y 29=algebraMap ℚ E (-1)*(u 8)^0*(dispArgs y d u 1)^0
    rw [hb]
    norm_num
  · change w 3=algebraMap ℚ E (1)*(u 8)^0*(u 2)^1
    rw [hf]
    norm_num
  · change w 4=algebraMap ℚ E (0)*(u 8)^0*(dispArgs y d u 3)^0
    rw [hg]
    norm_num
  · change 0=algebraMap ℚ E (0)*(u 8)^0*(dispArgs y d u 4)^0
    norm_num
  · change w 5=algebraMap ℚ E (1)*(u 8)^0*(u 5)^1
    rw [ht]
    norm_num
  · change 0=algebraMap ℚ E (0)*(u 8)^0*(dispArgs y d u 6)^0
    norm_num
  · change w 6=algebraMap ℚ E (1)*(u 8)^0*(u 7)^1
    rw [hc']
    norm_num
  · change w 7=algebraMap ℚ E (0)*(u 8)^0*(dispArgs y d u 8)^0
    rw [hs]
    norm_num
  · change w 8=algebraMap ℚ E (0)*(u 8)^0*(dispArgs y d u 9)^0
    rw [hr]
    norm_num
  · change Y 30=algebraMap ℚ E (1)*(u 8)^1*(y 30)^1
    rw [hY 30,show dst₂ (30:Fin 31)%2=1 by decide,
      show (30:Fin 31).val%2=0 by decide]
    norm_num
  · change Y 29=algebraMap ℚ E (24)*(u 8)^0*(dispArgs y d u 11)^0
    rw [h29]
    norm_num
  · change Y 27-algebraMap ℚ E (7/8)*Y 30*Y 29=algebraMap ℚ E (1)*(u 8)^1*((y 27/shiftRatio y-21*y 30))^1
    rw [h29]
    rw [hY 27,show dst₂ (27:Fin 31)%2=1 by decide,
      show (27:Fin 31).val%2=1 by decide]
    rw [hY 30,show dst₂ (30:Fin 31)%2=1 by decide,
      show (30:Fin 31).val%2=0 by decide]
    norm_num [map_div₀]
    ring
  · change Y 28=algebraMap ℚ E (1)*(u 8)^0*(y 28)^1
    rw [hY 28,show dst₂ (28:Fin 31)%2=0 by decide,
      show (28:Fin 31).val%2=0 by decide]
    norm_num
  · change Y 25=algebraMap ℚ E (1)*(u 8)^0*(y 25/shiftRatio y)^1
    rw [hY 25,show dst₂ (25:Fin 31)%2=0 by decide,
      show (25:Fin 31).val%2=1 by decide]
    norm_num
  · change Y 26=algebraMap ℚ E (1)*(u 8)^1*(y 26)^1
    rw [hY 26,show dst₂ (26:Fin 31)%2=1 by decide,
      show (26:Fin 31).val%2=0 by decide]
    norm_num
  · change Y 23=algebraMap ℚ E (1)*(u 8)^1*((y 23/shiftRatio y))^1
    rw [hY 23,show dst₂ (23:Fin 31)%2=1 by decide,
      show (23:Fin 31).val%2=1 by decide]
    norm_num
    ring
  · change Y 24=algebraMap ℚ E (1)*(u 8)^0*(y 24)^1
    rw [hY 24,show dst₂ (24:Fin 31)%2=0 by decide,
      show (24:Fin 31).val%2=0 by decide]
    norm_num
  · change Y 22=algebraMap ℚ E (1)*(u 8)^1*(y 22)^1
    rw [hY 22,show dst₂ (22:Fin 31)%2=1 by decide,
      show (22:Fin 31).val%2=0 by decide]
    norm_num
  · change Y 21=algebraMap ℚ E (1)*(u 8)^0*(y 21/shiftRatio y)^1
    rw [hY 21,show dst₂ (21:Fin 31)%2=0 by decide,
      show (21:Fin 31).val%2=1 by decide]
    norm_num
  · change 3*w 9=algebraMap ℚ E (0)*(u 8)^0*(dispArgs y d u 20)^0
    rw [he]
    norm_num
  · change Y 1=algebraMap ℚ E (1)*(u 8)^0*((y 1/shiftRatio y))^1
    rw [hY 1,show dst₂ (1:Fin 31)%2=0 by decide,
      show (1:Fin 31).val%2=1 by decide]
    norm_num
  · change Y 2=algebraMap ℚ E (1)*(u 8)^1*(y 2)^1
    rw [hY 2,show dst₂ (2:Fin 31)%2=1 by decide,
      show (2:Fin 31).val%2=0 by decide]
    norm_num
  · change Y 3=algebraMap ℚ E (1)*(u 8)^1*((y 3/shiftRatio y))^1
    rw [hY 3,show dst₂ (3:Fin 31)%2=1 by decide,
      show (3:Fin 31).val%2=1 by decide]
    norm_num
    ring
  · change w 2=algebraMap ℚ E (1)*(u 8)^0*(d)^1
    rw [hd]
    norm_num
  · change Y 5=algebraMap ℚ E (1)*(u 8)^0*((y 5/shiftRatio y))^1
    rw [hY 5,show dst₂ (5:Fin 31)%2=0 by decide,
      show (5:Fin 31).val%2=1 by decide]
    norm_num
  · change Y 6=algebraMap ℚ E (1)*(u 8)^1*(y 6)^1
    rw [hY 6,show dst₂ (6:Fin 31)%2=1 by decide,
      show (6:Fin 31).val%2=0 by decide]
    norm_num
  · change Y 7=algebraMap ℚ E (1)*(u 8)^1*((y 7/shiftRatio y))^1
    rw [hY 7,show dst₂ (7:Fin 31)%2=1 by decide,
      show (7:Fin 31).val%2=1 by decide]
    norm_num
    ring
  · change Y 8=algebraMap ℚ E (1)*(u 8)^0*(y 8)^1
    rw [hY 8,show dst₂ (8:Fin 31)%2=0 by decide,
      show (8:Fin 31).val%2=0 by decide]
    norm_num
  · change Y 9=algebraMap ℚ E (1)*(u 8)^0*((y 9/shiftRatio y))^1
    rw [hY 9,show dst₂ (9:Fin 31)%2=0 by decide,
      show (9:Fin 31).val%2=1 by decide]
    norm_num
  · change Y 10=algebraMap ℚ E (1)*(u 8)^1*(y 10)^1
    rw [hY 10,show dst₂ (10:Fin 31)%2=1 by decide,
      show (10:Fin 31).val%2=0 by decide]
    norm_num
  · change Y 11=algebraMap ℚ E (1)*(u 8)^1*((y 11/shiftRatio y))^1
    rw [hY 11,show dst₂ (11:Fin 31)%2=1 by decide,
      show (11:Fin 31).val%2=1 by decide]
    norm_num
    ring
  · change Y 12=algebraMap ℚ E (1)*(u 8)^0*(y 12)^1
    rw [hY 12,show dst₂ (12:Fin 31)%2=0 by decide,
      show (12:Fin 31).val%2=0 by decide]
    norm_num
  · change Y 13=algebraMap ℚ E (1)*(u 8)^0*((y 13/shiftRatio y))^1
    rw [hY 13,show dst₂ (13:Fin 31)%2=0 by decide,
      show (13:Fin 31).val%2=1 by decide]
    norm_num
  · change Y 14=algebraMap ℚ E (1)*(u 8)^1*(y 14)^1
    rw [hY 14,show dst₂ (14:Fin 31)%2=1 by decide,
      show (14:Fin 31).val%2=0 by decide]
    norm_num
  · change Y 15=algebraMap ℚ E (1)*(u 8)^1*((y 15/shiftRatio y))^1
    rw [hY 15,show dst₂ (15:Fin 31)%2=1 by decide,
      show (15:Fin 31).val%2=1 by decide]
    norm_num
    ring
  · change Y 16=algebraMap ℚ E (1)*(u 8)^0*(y 16)^1
    rw [hY 16,show dst₂ (16:Fin 31)%2=0 by decide,
      show (16:Fin 31).val%2=0 by decide]
    norm_num
  · change Y 17=algebraMap ℚ E (1)*(u 8)^0*(shiftMissing (shiftLabels y d))^1
    rw [shift_args_missing y d hy hc]
    rw [hY 17,show dst₂ (17:Fin 31)%2=0 by decide,
      show (17:Fin 31).val%2=1 by decide]
    norm_num
  · change Y 18=algebraMap ℚ E (1)*(u 8)^1*(y 18)^1
    rw [hY 18,show dst₂ (18:Fin 31)%2=1 by decide,
      show (18:Fin 31).val%2=0 by decide]
    norm_num
  · change Y 19=algebraMap ℚ E (1)*(u 8)^1*((y 19/shiftRatio y))^1
    rw [hY 19,show dst₂ (19:Fin 31)%2=1 by decide,
      show (19:Fin 31).val%2=1 by decide]
    norm_num
    ring
  · change Y 20=algebraMap ℚ E (1)*(u 8)^0*(y 20)^1
    rw [hY 20,show dst₂ (20:Fin 31)%2=0 by decide,
      show (20:Fin 31).val%2=0 by decide]
    norm_num

#print axioms dispFill
#print axioms dispArgs
#print axioms disp_key_transport
#print axioms disp_transport
#print axioms disp_match
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
