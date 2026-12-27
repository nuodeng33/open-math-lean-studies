import SecondFiniteBiJetActualLow
import SecondFiniteBiDirectDiv016
import SecondFiniteBiDirectDiv017
namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB MF25.ReflectionSixthPacket.RatJet
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {A:Type} [CommRing A] [Nontrivial A] [Algebra ℚ A]
def biHighValue668:RP:=decodeRatChunks [(16,0x10000000200000104000000000000000000000000000000000004000000000000000000000000000100080000000b00000104000000000000000000000000000000000000100000000004000000000000000000010000000200000104000000000000000000000000000000000000100000000000000000000000004000030000000500000104000000000000000000000000000000000000004000000100000000000000000000200000001e00000104000000000000000000000000000000000000004000000004100000000000000000040000000700000104000000000000000000000000000000000000004000000004000000000000000100040000000700000104000000000000000000000000000000000000004000000000100000000000004000010000000500000104000000000000000000000000000000000000004000000000000000000000004100010000000300000104000000000000000000000000000000000000000100004000000000000000000000030000000500000104000000000000000000000000000000000000000004100000000000000000000000030000000800000104000000000000000000000000000000000000000004004004000000000000000000030000000800000104000000000000000000000000000000000000000000104000100000000000000000030000000400000104000000000000000000000000000000000000000000008100000000000000000000060000000f000001040000000000000000000000000000000000000000000080041000000000000000000100000021000001040000000000000000000000000000000000000000000080000000000000000041000300000004000001040000000000000000000000000000000000000000000000000000000000041000),
  (13,0x1000000020000010400000400000000000000000000000000000000000000000000000000000000000001000000030000010400000000000000000000000000020000000000000000010000000000000000000001000000f100000104000000000000000000000000000200000000000000000000000000000000004100010000000200000104000000000000000000000000000100000000000100000000000000000000000000040000000700000104000000000000000000000000000100000000000004000004000000000000000000010000000500000104000000000000000000000000000100000000000004000000000000000000004000040000000700000104000000000000000000000000000100000000000000100000100000000000000000010000000500000104000000000000000000000000000100000000000000100000000000000000000100200000002a00000104000000000000000000000000000100000000000000004004100000000000000000040000000e00000104000000000000000000000000000100000000000000004004000000000000000100040000000e0000010400000000000000000000000000010000000000000000400010000000000000400001000000b400000104000000000000000000000000000100000000000000004000000000000000004100080000000b000001040000000000000000000000000000000000040000000000001000000000000000)]
def biHighValue683:RP:=decodeRatChunks [(11,0x1000000030000010400000000000000000000000000010000000000000000010000000000000000000001000000f100000104000000000000000000000000000100000000000000000000000000000000004100020000000200000104000000000000000000000000000000000000000100000000000000000000000000080000000700000104000000000000000000000000000000000000000004000004000000000000000000010000000300000104000000000000000000000000000000000000000004000000000000000000004000080000000700000104000000000000000000000000000000000000000000100000100000000000000000010000000300000104000000000000000000000000000000000000000000100000000000000000000100400000002a00000104000000000000000000000000000000000000000000004004100000000000000000080000000e00000104000000000000000000000000000000000000000000004004000000000000000100080000000e00000104000000000000000000000000000000000000000000004000100000000000004000010000005a000001040000000000000000000000000000000000000000000040000000000000000041)]
def biHighValue690:RP:=decodeRatChunks [(2,0x1000000020000010400000000000000000000000000000000000000000000010000000000000000000001000000f0000001040000000000000000000000000000000000000000000000000000000000000041)]
theorem biActual_HighVP (x:ℕ→A) (hx:(x 43)^2=0) (hy:(x 44)^2=0):
    vOf (biActualY x) (sectionT (biActualY x) (biActualInput x))=slotPoly (biEvalSlotTable x biDirectDiv017Q) ∧
    pOf (biActualY x) (sectionT (biActualY x) (biActualInput x))=slotPoly (biEvalSlotTable x biDirectDiv016R):=by
  have d0:=congrArg Prod.fst (biDirectDiv015_sound x hx hy)
  have d1:=biDirectDiv016_sound x hx hy
  have h0:biActualY x /ₘ sectionT (biActualY x) (biActualInput x)=slotPoly (biEvalSlotTable x biDirectDiv016P):=by
    rw [biActual_T6 x hx hy];exact d0
  constructor
  · unfold vOf;rw [h0,biActual_T6 x hx hy];exact congrArg Prod.fst d1
  · unfold pOf;rw [h0,biActual_T6 x hx hy];exact congrArg Prod.snd d1

theorem biActual_HighWL (x:ℕ→A) (hx:(x 43)^2=0) (hy:(x 44)^2=0):
    wOf (biActualY x) (sectionT (biActualY x) (biActualInput x))=slotPoly (biEvalSlotTable x biDirectDiv017H) ∧
    lOf (biActualY x) (sectionT (biActualY x) (biActualInput x))=slotPoly (biEvalSlotTable x biDirectDiv017R):=by
  have hV:=(biActual_HighVP x hx hy).1
  constructor
  · unfold wOf;rw [hV,biActual_T6 x hx hy];exact congrArg Prod.fst (biDirectDiv017_sound x hx hy)
  · unfold lOf;rw [hV,biActual_T6 x hx hy];exact congrArg Prod.snd (biDirectDiv017_sound x hx hy)

theorem biActual_h0 (x:ℕ→A) (hx:(x 43)^2=0) (hy:(x 44)^2=0):
    (pOf (biActualY x) (sectionT (biActualY x) (biActualInput x))).coeff 7=evalR 45 x biHighValue668:=by
  rw [(biActual_HighVP x hx hy).2,slotPoly_coeff]
  change evalR 45 x biDirectDiv016Value668=_
  have h:biDirectDiv016Value668=biHighValue668:=by decide +kernel
  rw [h]
theorem biActual_h1 (x:ℕ→A) (hx:(x 43)^2=0) (hy:(x 44)^2=0):
    (lOf (biActualY x) (sectionT (biActualY x) (biActualInput x))).coeff 3-(wOf (biActualY x) (sectionT (biActualY x) (biActualInput x))).coeff 2*(biActualInput x).g-(wOf (biActualY x) (sectionT (biActualY x) (biActualInput x))).coeff 1*(biActualInput x).f=evalR 45 x biHighValue683:=by
  rw [(biActual_HighWL x hx hy).1,(biActual_HighWL x hx hy).2,slotPoly_coeff,slotPoly_coeff,slotPoly_coeff]
  exact secondBiExpr_checked x hx hy (.sub (.sub (.lit biDirectDiv017Value679) (.mul (.lit biDirectDiv017Value173) (.lit biActualValue3))) (.mul (.lit biDirectDiv017Value172) (.lit biActualValue2))) biHighValue683 (by decide +kernel) (by decide +kernel)
theorem biActual_H (x:ℕ→A) (hx:(x 43)^2=0) (hy:(x 44)^2=0):
    3*hOf (biActualY x) (sectionT (biActualY x) (biActualInput x))=evalR 45 x biHighValue690:=by
  unfold hOf
  rw [(biActual_HighVP x hx hy).1,(biActual_HighWL x hx hy).1]
  simp only [slotPoly_coeff]
  have h:=secondBiExpr_checked x hx hy (.scale 3 (.add (.sub (.sub (.lit biDirectDiv017Value237) (.mul (.lit biDirectDiv017Value136) (.lit biDirectDiv017Value172))) (.mul (.lit biDirectDiv017Value135) (.lit biDirectDiv017Value173))) (.mul (.scale 2 (.lit biDirectDiv017Value173)) (.lit biDirectDiv017Value172)))) biHighValue690 (by decide +kernel) (by decide +kernel)
  change 3*(evalR 45 x biDirectDiv017Value237-evalR 45 x biDirectDiv017Value136*evalR 45 x biDirectDiv017Value172-evalR 45 x biDirectDiv017Value135*evalR 45 x biDirectDiv017Value173+2*evalR 45 x biDirectDiv017Value173*evalR 45 x biDirectDiv017Value172)=_
  simpa only [secondBiExprEval,map_ofNat] using h
theorem biActual_corrected3 (x:ℕ→A) (hx:(x 43)^2=0) (hy:(x 44)^2=0):
    (finiteLowProgram (biActualY x) (biActualInput x) (biActualE x)).coeff 7-algebraMap ℚ A (1/4)*
      ((biActualY x).coeff 29*(finiteLowProgram (biActualY x) (biActualInput x) (biActualE x)).coeff 10+(biActualY x).coeff 30*(finiteLowProgram (biActualY x) (biActualInput x) (biActualE x)).coeff 9)=evalR 45 x biActualLowValue1005:=by
  rw [biActual_raw3 x hx hy,biActual_raw1 x hx hy,biActual_raw2 x hx hy]
  unfold biActualY
  rw [slotPoly_coeff,slotPoly_coeff]
  exact secondBiExpr_checked x hx hy (.sub (.lit biActualLowValue980) (.scale (1/4) (.add (.mul (.lit biDirectDiv000Value11) (.lit biActualLowValue986)) (.mul (.lit biDirectDiv000Value10) (.lit biActualLowValue984))))) biActualLowValue1005 (by decide +kernel) (by decide +kernel)
theorem biActual_corrected6 (x:ℕ→A) (hx:(x 43)^2=0) (hy:(x 44)^2=0):
    (finiteLowProgram (biActualY x) (biActualInput x) (biActualE x)).coeff 3-algebraMap ℚ A (1/8)*
      ((biActualY x).coeff 29*(finiteLowProgram (biActualY x) (biActualInput x) (biActualE x)).coeff 6+(biActualY x).coeff 30*(finiteLowProgram (biActualY x) (biActualInput x) (biActualE x)).coeff 5)=evalR 45 x biActualLowValue1010:=by
  rw [biActual_raw6 x hx hy,biActual_raw4 x hx hy,biActual_raw5 x hx hy]
  unfold biActualY
  rw [slotPoly_coeff,slotPoly_coeff]
  exact secondBiExpr_checked x hx hy (.sub (.lit biActualLowValue997) (.scale (1/8) (.add (.mul (.lit biDirectDiv000Value11) (.lit biActualLowValue1000)) (.mul (.lit biDirectDiv000Value10) (.lit biActualLowValue999))))) biActualLowValue1010 (by decide +kernel) (by decide +kernel)
#print axioms biActual_HighVP
#print axioms biActual_HighWL
#print axioms biActual_h0
#print axioms biActual_h1
#print axioms biActual_H
#print axioms biActual_corrected3
#print axioms biActual_corrected6
end
end MultiplicationBudget.BRowBridge
