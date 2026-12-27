import SecondFiniteBiJetActualT3
import SecondFiniteBiDirectDiv009
import SecondFiniteBiDirectDiv010
import SecondFiniteBiDirectDiv011
namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB MF25.ReflectionSixthPacket.RatJet
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {A:Type} [CommRing A] [Nontrivial A] [Algebra ℚ A]
theorem biActual_T3_P (x:ℕ→A) (hx:(x 43)^2=0) (hy:(x 44)^2=0):
    pOf (biActualY x) (T3 (biActualY x) (biActualInput x))=slotPoly (biEvalSlotTable x biDirectDiv010R):=by
  have d0:=congrArg Prod.fst (biDirectDiv009_sound x hx hy)
  have h0:biActualY x /ₘ (T3 (biActualY x) (biActualInput x))=slotPoly (biEvalSlotTable x biDirectDiv010P):=by
    rw [biActual_T3 x hx hy]; exact d0
  have d1:=congrArg Prod.snd (biDirectDiv010_sound x hx hy)
  unfold pOf
  rw [h0,biActual_T3 x hx hy]
  exact d1
theorem biActual_T4 (x:ℕ→A) (hx:(x 43)^2=0) (hy:(x 44)^2=0):
    T4 (biActualY x) (biActualInput x)=slotPoly (biEvalSlotTable x biDirectDiv011Q):=by
  have ht:algebraMap ℚ A (1/2)*evalR 45 x biDirectDiv010Value425=evalR 45 x biDirectDiv011Value430:=checked_scale 45 x _ _ (1/2) (by decide +kernel)
  have hc:half ((pOf (biActualY x) (T3 (biActualY x) (biActualInput x))).coeff 11-0)=evalR 45 x biDirectDiv011Value430:=by
    rw [biActual_T3_P x hx hy,slotPoly_coeff]
    change half (evalR 45 x biDirectDiv010Value425-0)=_
    rw [sub_zero,half,ht]
  unfold T4 fixP
  simp only [show (biActualInput x).x=0 from rfl,zero_mul]
  rw [hc]
  rw [biActual_T3 x hx hy]
  symm
  apply slotPoly_add_at _ _ _ 3 13 (by simp [biEvalSlotTable,biDirectDiv009Q]) (by simp [biEvalSlotTable,biDirectDiv011Q]) (by decide)
  intro i hi
  interval_cases i <;> simp [biEvalSlotTable,biDirectDiv011Q,biDirectDiv009Q]
  all_goals rfl
#print axioms biActual_T3_P
#print axioms biActual_T4
end
end MultiplicationBudget.BRowBridge
