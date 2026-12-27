import SecondFiniteBiJetActualT1
import SecondFiniteBiDirectDiv003
import SecondFiniteBiDirectDiv004
import SecondFiniteBiDirectDiv005
import SecondFiniteBiDirectDiv006
namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB MF25.ReflectionSixthPacket.RatJet
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {A:Type} [CommRing A] [Nontrivial A] [Algebra ℚ A]
def biStage2Numerator:RP:=[(29642774844752946028434172162224104410437116074403984394101141506025761187827712,(1:ℚ)/1),(29642774844752946028434172162224104410437116074403984394403372960929418481500161,(3:ℚ)/1),(29642774844752946028434172162224104410437116074403984394403374113850923088347136,(-7:ℚ)/8),(29642774844752946028434172162224104410437116074403985632041180791406036086947840,(1:ℚ)/1),(29642774844752946028434172162224104432737861272934607535636859778674122693804033,(-6:ℚ)/1),(29642774844752946028434172162224104432737861272934607535636860931595627300651008,(3:ℚ)/4)]
theorem biActual_T1_L (x:ℕ→A) (hx:(x 43)^2=0) (hy:(x 44)^2=0):
    lOf (biActualY x) (T1 (biActualY x) (biActualInput x))=slotPoly (biEvalSlotTable x biDirectDiv005R):=by
  have d0:=congrArg Prod.fst (biDirectDiv003_sound x hx hy)
  have h0:biActualY x /ₘ (T1 (biActualY x) (biActualInput x))=slotPoly (biEvalSlotTable x biDirectDiv004P):=by
    rw [biActual_T1 x hx hy]; exact d0
  have d1:=congrArg Prod.fst (biDirectDiv004_sound x hx hy)
  have d2:=congrArg Prod.snd (biDirectDiv005_sound x hx hy)
  have h1:(biActualY x /ₘ (T1 (biActualY x) (biActualInput x))) /ₘ (T1 (biActualY x) (biActualInput x))=slotPoly (biEvalSlotTable x biDirectDiv005Q):=by
    rw [h0,biActual_T1 x hx hy];exact d1
  unfold lOf vOf
  rw [h1,biActual_T1 x hx hy]
  exact d2
theorem biActual_T2 (x:ℕ→A) (hx:(x 43)^2=0) (hy:(x 44)^2=0):
    T2 (biActualY x) (biActualInput x)=slotPoly (biEvalSlotTable x biDirectDiv006Q):=by
  have hs:evalR 45 x biActualValue2-evalR 45 x biDirectDiv005Value203=evalR 45 x biStage2Numerator:=checked_sub 45 x _ _ _ (by decide +kernel)
  have ht:algebraMap ℚ A (1/3)*evalR 45 x biStage2Numerator=evalR 45 x biDirectDiv006Value250:=checked_scale 45 x _ _ (1/3) (by decide +kernel)
  have hc:third ((biActualInput x).f-(lOf (biActualY x) (T1 (biActualY x) (biActualInput x))).coeff 6)=evalR 45 x biDirectDiv006Value250:=by
    rw [biActual_T1_L x hx hy,slotPoly_coeff]
    change third (evalR 45 x biActualValue2-evalR 45 x biDirectDiv005Value203)=_
    rw [third,hs,ht]
  unfold T2 fixL
  rw [hc]
  rw [biActual_T1 x hx hy]
  symm
  apply slotPoly_add_at _ _ _ 6 13 (by simp [biEvalSlotTable,biDirectDiv003Q]) (by simp [biEvalSlotTable,biDirectDiv006Q]) (by decide)
  intro i hi
  interval_cases i <;> simp [biEvalSlotTable,biDirectDiv006Q,biDirectDiv003Q]
  all_goals rfl
#print axioms biActual_T1_L
#print axioms biActual_T2
end
end MultiplicationBudget.BRowBridge
