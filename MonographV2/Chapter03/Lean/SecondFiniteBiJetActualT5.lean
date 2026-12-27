import SecondFiniteBiJetActualT4
import SecondFiniteBiDirectDiv011
import SecondFiniteBiDirectDiv012
import SecondFiniteBiDirectDiv013
namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB MF25.ReflectionSixthPacket.RatJet
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {A:Type} [CommRing A] [Nontrivial A] [Algebra ℚ A]
theorem biActual_T4_P (x:ℕ→A) (hx:(x 43)^2=0) (hy:(x 44)^2=0):
    pOf (biActualY x) (T4 (biActualY x) (biActualInput x))=slotPoly (biEvalSlotTable x biDirectDiv012R):=by
  have d0:=congrArg Prod.fst (biDirectDiv011_sound x hx hy)
  have h0:biActualY x /ₘ (T4 (biActualY x) (biActualInput x))=slotPoly (biEvalSlotTable x biDirectDiv012P):=by
    rw [biActual_T4 x hx hy]; exact d0
  have d1:=congrArg Prod.snd (biDirectDiv012_sound x hx hy)
  unfold pOf
  rw [h0,biActual_T4 x hx hy]
  exact d1
theorem biActual_T5 (x:ℕ→A) (hx:(x 43)^2=0) (hy:(x 44)^2=0):
    T5 (biActualY x) (biActualInput x)=slotPoly (biEvalSlotTable x biDirectDiv013Q):=by
  have ht:algebraMap ℚ A (1/2)*evalR 45 x biDirectDiv012Value329=evalR 45 x biDirectDiv013Value484:=checked_scale 45 x _ _ (1/2) (by decide +kernel)
  have hc:half ((pOf (biActualY x) (T4 (biActualY x) (biActualInput x))).coeff 10-0)=evalR 45 x biDirectDiv013Value484:=by
    rw [biActual_T4_P x hx hy,slotPoly_coeff]
    change half (evalR 45 x biDirectDiv012Value329-0)=_
    rw [sub_zero,half,ht]
  unfold T5 fixP
  rw [hc]
  rw [biActual_T4 x hx hy]
  symm
  apply slotPoly_add_at _ _ _ 2 13 (by simp [biEvalSlotTable,biDirectDiv011Q]) (by simp [biEvalSlotTable,biDirectDiv013Q]) (by decide)
  intro i hi
  interval_cases i <;> simp [biEvalSlotTable,biDirectDiv013Q,biDirectDiv011Q]
  all_goals rfl
#print axioms biActual_T4_P
#print axioms biActual_T5
end
end MultiplicationBudget.BRowBridge
