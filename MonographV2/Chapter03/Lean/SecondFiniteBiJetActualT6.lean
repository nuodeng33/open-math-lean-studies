import SecondFiniteBiJetActualT5
import SecondFiniteBiDirectDiv013
import SecondFiniteBiDirectDiv014
import SecondFiniteBiDirectDiv015
namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB MF25.ReflectionSixthPacket.RatJet
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {A:Type} [CommRing A] [Nontrivial A] [Algebra ℚ A]
theorem biActual_T5_P (x:ℕ→A) (hx:(x 43)^2=0) (hy:(x 44)^2=0):
    pOf (biActualY x) (T5 (biActualY x) (biActualInput x))=slotPoly (biEvalSlotTable x biDirectDiv014R):=by
  have d0:=congrArg Prod.fst (biDirectDiv013_sound x hx hy)
  have h0:biActualY x /ₘ (T5 (biActualY x) (biActualInput x))=slotPoly (biEvalSlotTable x biDirectDiv014P):=by
    rw [biActual_T5 x hx hy]; exact d0
  have d1:=congrArg Prod.snd (biDirectDiv014_sound x hx hy)
  unfold pOf
  rw [h0,biActual_T5 x hx hy]
  exact d1
theorem biActual_T6 (x:ℕ→A) (hx:(x 43)^2=0) (hy:(x 44)^2=0):
    sectionT (biActualY x) (biActualInput x)=slotPoly (biEvalSlotTable x biDirectDiv015Q):=by
  have ht:algebraMap ℚ A (1/2)*evalR 45 x biDirectDiv014Value429=evalR 45 x biDirectDiv015Value572:=checked_scale 45 x _ _ (1/2) (by decide +kernel)
  have hc:half ((pOf (biActualY x) (T5 (biActualY x) (biActualInput x))).coeff 9-0)=evalR 45 x biDirectDiv015Value572:=by
    rw [biActual_T5_P x hx hy,slotPoly_coeff]
    change half (evalR 45 x biDirectDiv014Value429-0)=_
    rw [sub_zero,half,ht]
  unfold sectionT fixP
  simp only [show (biActualInput x).x=0 from rfl,mul_zero,zero_mul]
  rw [hc]
  rw [biActual_T5 x hx hy]
  symm
  apply slotPoly_add_at _ _ _ 1 13 (by simp [biEvalSlotTable,biDirectDiv013Q]) (by simp [biEvalSlotTable,biDirectDiv015Q]) (by decide)
  intro i hi
  interval_cases i <;> simp [biEvalSlotTable,biDirectDiv015Q,biDirectDiv013Q]
  all_goals rfl
#print axioms biActual_T5_P
#print axioms biActual_T6
end
end MultiplicationBudget.BRowBridge
