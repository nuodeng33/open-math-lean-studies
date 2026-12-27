import SecondFiniteBiJetActualT2
import SecondFiniteBiDirectDiv006
import SecondFiniteBiDirectDiv007
import SecondFiniteBiDirectDiv008
import SecondFiniteBiDirectDiv009
namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB MF25.ReflectionSixthPacket.RatJet
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {A:Type} [CommRing A] [Nontrivial A] [Algebra ℚ A]
def biStage3Numerator:RP:=[(463168356949264781694283940034751631413079938662562256157830336031652518821888,(1:ℚ)/1),(463168356949264781694283940034751631413079938662562256460061790935309812236352,(3:ℚ)/1),(463168356949264781694283940034751631413079938662562256460135577911604650442752,(-7:ℚ)/8),(463168356949264781694283940034751631413079938662562275500643449865719313858560,(1:ℚ)/1),(463168356949264781694283940034751653713825137193185397693548608680014024540224,(-6:ℚ)/1),(463168356949264781694283940034751653713825137193185397693622395656308862746624,(3:ℚ)/4)]
theorem biActual_T2_L (x:ℕ→A) (hx:(x 43)^2=0) (hy:(x 44)^2=0):
    lOf (biActualY x) (T2 (biActualY x) (biActualInput x))=slotPoly (biEvalSlotTable x biDirectDiv008R):=by
  have d0:=congrArg Prod.fst (biDirectDiv006_sound x hx hy)
  have h0:biActualY x /ₘ (T2 (biActualY x) (biActualInput x))=slotPoly (biEvalSlotTable x biDirectDiv007P):=by
    rw [biActual_T2 x hx hy]; exact d0
  have d1:=congrArg Prod.fst (biDirectDiv007_sound x hx hy)
  have d2:=congrArg Prod.snd (biDirectDiv008_sound x hx hy)
  have h1:(biActualY x /ₘ (T2 (biActualY x) (biActualInput x))) /ₘ (T2 (biActualY x) (biActualInput x))=slotPoly (biEvalSlotTable x biDirectDiv008Q):=by
    rw [h0,biActual_T2 x hx hy];exact d1
  unfold lOf vOf
  rw [h1,biActual_T2 x hx hy]
  exact d2
theorem biActual_T3 (x:ℕ→A) (hx:(x 43)^2=0) (hy:(x 44)^2=0):
    T3 (biActualY x) (biActualInput x)=slotPoly (biEvalSlotTable x biDirectDiv009Q):=by
  have hs:evalR 45 x biActualValue3-evalR 45 x biDirectDiv008Value201=evalR 45 x biStage3Numerator:=checked_sub 45 x _ _ _ (by decide +kernel)
  have ht:algebraMap ℚ A (1/3)*evalR 45 x biStage3Numerator=evalR 45 x biDirectDiv009Value338:=checked_scale 45 x _ _ (1/3) (by decide +kernel)
  have hc:third ((biActualInput x).g-(lOf (biActualY x) (T2 (biActualY x) (biActualInput x))).coeff 5)=evalR 45 x biDirectDiv009Value338:=by
    rw [biActual_T2_L x hx hy,slotPoly_coeff]
    change third (evalR 45 x biActualValue3-evalR 45 x biDirectDiv008Value201)=_
    rw [third,hs,ht]
  unfold T3 fixL
  rw [hc]
  rw [biActual_T2 x hx hy]
  symm
  apply slotPoly_add_at _ _ _ 5 13 (by simp [biEvalSlotTable,biDirectDiv006Q]) (by simp [biEvalSlotTable,biDirectDiv009Q]) (by decide)
  intro i hi
  interval_cases i <;> simp [biEvalSlotTable,biDirectDiv009Q,biDirectDiv006Q]
  all_goals rfl
#print axioms biActual_T2_L
#print axioms biActual_T3
end
end MultiplicationBudget.BRowBridge
