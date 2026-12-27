import FirstPeakTieNumbers4

/-! Exact comparison with the integral numerators in the balanced pole certificate. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Tie
open Polynomial OrderedB BRowBridge
open MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 8500000
set_option maxRecDepth 48000

def numerator7 := ((((((((((((num 6966*repeated (u 0) 9)+
    (emptyNum-((num 381834*repeated (u 0) 7)*u 1)))+
    (emptyNum-((num 3294*repeated (u 0) 7)*u 2)))+
    (num 2361366*repeated (u 0) 7))+
    ((num 36666*repeated (u 0) 6)*u 3))+
    ((num 275724*repeated (u 0) 5)*repeated (u 1) 3))+
    (emptyNum-((num 5196150*repeated (u 0) 5)*repeated (u 1) 2)))+
    (((num 174474*repeated (u 0) 5)*u 1)*u 2))+
    ((((((((emptyNum-(((num 68688*repeated (u 0) 5)*u 1)*u 4))+
    ((num 18240552*repeated (u 0) 5)*u 1))+
    ((num 630*repeated (u 0) 5)*repeated (u 2) 2))+
    (emptyNum-((num 855162*repeated (u 0) 5)*u 2)))+
    ((num 366444*repeated (u 0) 5)*u 4))+
    (emptyNum-(num 8536932*repeated (u 0) 5)))+
    (emptyNum-(((num 53460*repeated (u 0) 4)*repeated (u 1) 2)*u 3)))+
    (((num 555930*repeated (u 0) 4)*u 1)*u 3)))+
    (((((((((emptyNum-(((num 13140*repeated (u 0) 4)*u 2)*u 3))+
    (((num 4860*repeated (u 0) 4)*u 3)*u 4))+
    (emptyNum-((num 643770*repeated (u 0) 4)*u 3)))+
    ((num 1054620*repeated (u 0) 3)*repeated (u 1) 4))+
    (emptyNum-(((num 62640*repeated (u 0) 3)*repeated (u 1) 3)*u 2)))+
    (emptyNum-((num 8175060*repeated (u 0) 3)*repeated (u 1) 3)))+
    (((num 960660*repeated (u 0) 3)*repeated (u 1) 2)*u 2))+
    (emptyNum-(((num 541080*repeated (u 0) 3)*repeated (u 1) 2)*u 4)))+
    (((((((((num 15759036*repeated (u 0) 3)*repeated (u 1) 2)+
    (emptyNum-(((num 19305*repeated (u 0) 3)*u 1)*repeated (u 2) 2)))+
    ((((num 20520*repeated (u 0) 3)*u 1)*u 2)*u 4))+
    (emptyNum-(((num 2751300*repeated (u 0) 3)*u 1)*u 2)))+
    (((num 3240*repeated (u 0) 3)*u 1)*repeated (u 3) 2))+
    (((num 2160000*repeated (u 0) 3)*u 1)*u 4))+
    ((num 732402*repeated (u 0) 3)*u 1))+
    (emptyNum-((num 75*repeated (u 0) 3)*repeated (u 2) 3)))))+
    (((((((((((num 78615*repeated (u 0) 3)*repeated (u 2) 2)+
    (emptyNum-(((num 77760*repeated (u 0) 3)*u 2)*u 4)))+
    ((num 737910*repeated (u 0) 3)*u 2))+
    (emptyNum-((num 11610*repeated (u 0) 3)*repeated (u 3) 2)))+
    ((num 17820*repeated (u 0) 3)*u 5))+
    ((num 1620*repeated (u 0) 3)*repeated (u 4) 2))+
    (emptyNum-((num 1115856*repeated (u 0) 3)*u 4)))+
    (emptyNum-(num 3572394*repeated (u 0) 3)))+
    ((((((((emptyNum-(((num 169290*repeated (u 0) 2)*repeated (u 1) 3)*u 3))+
    ((((num 9126*repeated (u 0) 2)*repeated (u 1) 2)*u 2)*u 3))+
    (((num 687150*repeated (u 0) 2)*repeated (u 1) 2)*u 3))+
    (emptyNum-((((num 69228*repeated (u 0) 2)*u 1)*u 2)*u 3)))+
    ((((num 39690*repeated (u 0) 2)*u 1)*u 3)*u 4))+
    (emptyNum-(((num 250398*repeated (u 0) 2)*u 1)*u 3)))+
    (((num 999*repeated (u 0) 2)*repeated (u 2) 2)*u 3))+
    (emptyNum-((((num 1134*repeated (u 0) 2)*u 2)*u 3)*u 4))))+
    (((((((((((num 49356*repeated (u 0) 2)*u 2)*u 3)+
    (emptyNum-((num 63*repeated (u 0) 2)*repeated (u 3) 3)))+
    (emptyNum-(((num 58050*repeated (u 0) 2)*u 3)*u 4)))+
    (emptyNum-((num 244836*repeated (u 0) 2)*u 3)))+
    (emptyNum-((num 4212*u 0)*repeated (u 1) 6)))+
    ((num 301644*u 0)*repeated (u 1) 5))+
    (emptyNum-(((num 56160*u 0)*repeated (u 1) 4)*u 2)))+
    (((num 11016*u 0)*repeated (u 1) 4)*u 4))+
    ((((((((emptyNum-((num 1734750*u 0)*repeated (u 1) 4))+
    (((num 2250*u 0)*repeated (u 1) 3)*repeated (u 2) 2))+
    (((num 439380*u 0)*repeated (u 1) 3)*u 2))+
    (emptyNum-(((num 364176*u 0)*repeated (u 1) 3)*u 4)))+
    ((num 2472912*u 0)*repeated (u 1) 3))+
    (emptyNum-(((num 28971*u 0)*repeated (u 1) 2)*repeated (u 2) 2)))+
    ((((num 45360*u 0)*repeated (u 1) 2)*u 2)*u 4))+
    (emptyNum-(((num 784296*u 0)*repeated (u 1) 2)*u 2))))))+
    (((((((((((((num 7992*u 0)*repeated (u 1) 2)*repeated (u 3) 2)+
    (emptyNum-(((num 4860*u 0)*repeated (u 1) 2)*u 5)))+
    (((num 2916*u 0)*repeated (u 1) 2)*repeated (u 4) 2))+
    (((num 718956*u 0)*repeated (u 1) 2)*u 4))+
    (emptyNum-((num 371520*u 0)*repeated (u 1) 2)))+
    (((num 405*u 0)*u 1)*repeated (u 2) 3))+
    (emptyNum-((((num 1080*u 0)*u 1)*repeated (u 2) 2)*u 4)))+
    (((num 63558*u 0)*u 1)*repeated (u 2) 2))+
    ((((((((emptyNum-((((num 360*u 0)*u 1)*u 2)*repeated (u 3) 2))+
    (emptyNum-((((num 106920*u 0)*u 1)*u 2)*u 4)))+
    (((num 207846*u 0)*u 1)*u 2))+
    (emptyNum-(((num 10116*u 0)*u 1)*repeated (u 3) 2)))+
    (((num 30780*u 0)*u 1)*u 5))+
    (((num 20412*u 0)*u 1)*repeated (u 4) 2))+
    (emptyNum-(((num 251964*u 0)*u 1)*u 4)))+
    ((num 55188*u 0)*u 1)))+
    ((((((((((num 5*u 0)*repeated (u 2) 4)+
    (emptyNum-((num 1271*u 0)*repeated (u 2) 3)))+
    (((num 1944*u 0)*repeated (u 2) 2)*u 4))+
    (emptyNum-((num 16251*u 0)*repeated (u 2) 2)))+
    (((num 648*u 0)*u 2)*repeated (u 3) 2))+
    (emptyNum-(((num 1080*u 0)*u 2)*u 5)))+
    (((num 47304*u 0)*u 2)*u 4))+
    (emptyNum-((num 3962*u 0)*u 2)))+
    ((((((((emptyNum-(((num 648*u 0)*repeated (u 3) 2)*u 4))+
    (emptyNum-((num 3240*u 0)*repeated (u 3) 2)))+
    (emptyNum-((num 19170*u 0)*u 5)))+
    (emptyNum-((num 648*u 0)*repeated (u 4) 3)))+
    (emptyNum-((num 33534*u 0)*repeated (u 4) 2)))+
    ((num 13932*u 0)*u 4))+
    (emptyNum-(num 27850*u 0)))+
    ((num 324*repeated (u 1) 5)*u 3))))+
    ((((((((((emptyNum-((num 21654*repeated (u 1) 4)*u 3))+
    (((num 4014*repeated (u 1) 3)*u 2)*u 3))+
    (emptyNum-(((num 540*repeated (u 1) 3)*u 3)*u 4)))+
    ((num 54414*repeated (u 1) 3)*u 3))+
    (emptyNum-(((num 162*repeated (u 1) 2)*repeated (u 2) 2)*u 3)))+
    (emptyNum-(((num 12960*repeated (u 1) 2)*u 2)*u 3)))+
    (((num 8262*repeated (u 1) 2)*u 3)*u 4))+
    (emptyNum-((num 36126*repeated (u 1) 2)*u 3)))+
    ((((((((((num 684*u 1)*repeated (u 2) 2)*u 3)+
    (emptyNum-((((num 1026*u 1)*u 2)*u 3)*u 4)))+
    (((num 11106*u 1)*u 2)*u 3))+
    (emptyNum-((num 102*u 1)*repeated (u 3) 3)))+
    (((num 405*u 1)*u 3)*u 5))+
    (emptyNum-(((num 648*u 1)*u 3)*repeated (u 4) 2)))+
    (emptyNum-(((num 11016*u 1)*u 3)*u 4)))+
    ((num 1278*u 1)*u 3)))+
    (((((((((emptyNum-(repeated (u 2) 3*u 3))+
    (((num 18*repeated (u 2) 2)*u 3)*u 4))+
    (emptyNum-((num 708*repeated (u 2) 2)*u 3)))+
    ((num 3*u 2)*repeated (u 3) 3))+
    (((num 1782*u 2)*u 3)*u 4))+
    (emptyNum-((num 246*u 2)*u 3)))+
    (num 18*repeated (u 3) 3))+
    (emptyNum-((num 1215*u 3)*u 5)))+
    ((((emptyNum-((num 972*u 3)*repeated (u 4) 2))+
    ((num 198*u 3)*u 4))+
    ((num 81*u 3)*u 6))+
    (emptyNum-(num 530*u 3)))))))

theorem cert7 : Expr.agrees 0 (num 81*(correctedExpr 5)) numerator7=true := by decide +kernel

theorem answer7 {K : Type} [Field K] [CharZero K] (x : ℕ → K) (hx : x 0^(0+1)=0)
    (h : Eight (base x) (x 6) (x 7)) :
    refinedCNum_7 (x 1) (x 2) (x 3) (x 4) (x 6) (x 5) (x 7) 0 0 0=0 := by
  have r : numerator7.read x=refinedCNum_7 (x 1) (x 2) (x 3) (x 4) (x 6) (x 5) (x 7) 0 0 0 := by
    simp only [numerator7,refinedCNum_7,repeated_read,Expr.read_sub,Expr.read_add,
      Expr.read_mul,num_read,map_ofNat,emptyNum_read,zero_sub,var_read x (by decide : 0<42),var_read x (by decide : 1<42),var_read x (by decide : 2<42),var_read x (by decide : 3<42),var_read x (by decide : 4<42),var_read x (by decide : 5<42),var_read x (by decide : 6<42)]
  rw [←r,←Expr.eq_of_agrees x hx cert7,Expr.read_mul]
  suffices z : (correctedExpr 5).read x=0 by rw [z,mul_zero]
  simp only [corrected_slot x hx]
  exact h.r7

#print axioms cert7
#print axioms answer7
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Tie
