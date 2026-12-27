import FirstPeakTieNumbers4

/-! Exact comparison with the integral numerators in the balanced pole certificate. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Tie
open Polynomial OrderedB BRowBridge
open MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 8500000
set_option maxRecDepth 48000

def numerator6 := ((((((((((((emptyNum-(num 82458*repeated (u 0) 8))+
    ((num 171720*repeated (u 0) 6)*repeated (u 1) 2))+
    (emptyNum-((num 2041038*repeated (u 0) 6)*u 1)))+
    ((num 40068*repeated (u 0) 6)*u 2))+
    (emptyNum-((num 11988*repeated (u 0) 6)*u 4)))+
    (num 2512566*repeated (u 0) 6))+
    (emptyNum-(((num 23976*repeated (u 0) 5)*u 1)*u 3)))+
    ((num 93636*repeated (u 0) 5)*u 3))+
    (((((((((num 1321920*repeated (u 0) 4)*repeated (u 1) 3)+
    (emptyNum-(((num 55080*repeated (u 0) 4)*repeated (u 1) 2)*u 2)))+
    (emptyNum-((num 7888590*repeated (u 0) 4)*repeated (u 1) 2)))+
    (((num 554040*repeated (u 0) 4)*u 1)*u 2))+
    (emptyNum-(((num 194400*repeated (u 0) 4)*u 1)*u 4)))+
    ((num 8765010*repeated (u 0) 4)*u 1))+
    (emptyNum-((num 5940*repeated (u 0) 4)*repeated (u 2) 2)))+
    (((num 4860*repeated (u 0) 4)*u 2)*u 4)))+
    (((((((((emptyNum-((num 611010*repeated (u 0) 4)*u 2))+
    ((num 810*repeated (u 0) 4)*repeated (u 3) 2))+
    ((num 238140*repeated (u 0) 4)*u 4))+
    (emptyNum-(num 627210*repeated (u 0) 4)))+
    (emptyNum-(((num 178200*repeated (u 0) 3)*repeated (u 1) 2)*u 3)))+
    ((((num 6480*repeated (u 0) 3)*u 1)*u 2)*u 3))+
    (((num 579960*repeated (u 0) 3)*u 1)*u 3))+
    (emptyNum-(((num 22680*repeated (u 0) 3)*u 2)*u 3)))+
    ((((((((((num 3240*repeated (u 0) 3)*u 3)*u 4)+
    (emptyNum-((num 295488*repeated (u 0) 3)*u 3)))+
    (emptyNum-((num 33372*repeated (u 0) 2)*repeated (u 1) 5)))+
    ((num 1382670*repeated (u 0) 2)*repeated (u 1) 4))+
    (emptyNum-(((num 170910*repeated (u 0) 2)*repeated (u 1) 3)*u 2)))+
    (((num 16200*repeated (u 0) 2)*repeated (u 1) 3)*u 4))+
    (emptyNum-((num 4806540*repeated (u 0) 2)*repeated (u 1) 3)))+
    (((num 4320*repeated (u 0) 2)*repeated (u 1) 2)*repeated (u 2) 2))))+
    ((((((((((((num 771390*repeated (u 0) 2)*repeated (u 1) 2)*u 2)+
    (emptyNum-(((num 520020*repeated (u 0) 2)*repeated (u 1) 2)*u 4)))+
    ((num 3092688*repeated (u 0) 2)*repeated (u 1) 2))+
    (emptyNum-(((num 31995*repeated (u 0) 2)*u 1)*repeated (u 2) 2)))+
    ((((num 36450*repeated (u 0) 2)*u 1)*u 2)*u 4))+
    (emptyNum-(((num 565704*repeated (u 0) 2)*u 1)*u 2)))+
    (((num 7695*repeated (u 0) 2)*u 1)*repeated (u 3) 2))+
    (emptyNum-(((num 4860*repeated (u 0) 2)*u 1)*u 5)))+
    ((((((((((num 4860*repeated (u 0) 2)*u 1)*repeated (u 4) 2)+
    (((num 753300*repeated (u 0) 2)*u 1)*u 4))+
    ((num 356886*repeated (u 0) 2)*u 1))+
    ((num 270*repeated (u 0) 2)*repeated (u 2) 3))+
    (emptyNum-(((num 540*repeated (u 0) 2)*repeated (u 2) 2)*u 4)))+
    ((num 28485*repeated (u 0) 2)*repeated (u 2) 2))+
    (emptyNum-(((num 180*repeated (u 0) 2)*u 2)*repeated (u 3) 2)))+
    (emptyNum-(((num 49950*repeated (u 0) 2)*u 2)*u 4))))+
    (((((((((emptyNum-((num 94392*repeated (u 0) 2)*u 2))+
    (emptyNum-((num 12375*repeated (u 0) 2)*repeated (u 3) 2)))+
    ((num 2430*repeated (u 0) 2)*u 5))+
    (emptyNum-((num 12150*repeated (u 0) 2)*repeated (u 4) 2)))+
    (emptyNum-((num 247104*repeated (u 0) 2)*u 4)))+
    (num 161784*repeated (u 0) 2))+
    (((num 3672*u 0)*repeated (u 1) 4)*u 3))+
    (emptyNum-(((num 125712*u 0)*repeated (u 1) 3)*u 3)))+
    (((((((((((num 15012*u 0)*repeated (u 1) 2)*u 2)*u 3)+
    ((((num 1944*u 0)*repeated (u 1) 2)*u 3)*u 4))+
    (((num 216972*u 0)*repeated (u 1) 2)*u 3))+
    (emptyNum-((((num 360*u 0)*u 1)*repeated (u 2) 2)*u 3)))+
    (emptyNum-((((num 28116*u 0)*u 1)*u 2)*u 3)))+
    ((((num 26568*u 0)*u 1)*u 3)*u 4))+
    (emptyNum-(((num 79524*u 0)*u 1)*u 3)))+
    (((num 846*u 0)*repeated (u 2) 2)*u 3)))))+
    (((((((((((emptyNum-((((num 1188*u 0)*u 2)*u 3)*u 4))+
    (((num 4788*u 0)*u 2)*u 3))+
    (emptyNum-((num 138*u 0)*repeated (u 3) 3)))+
    (emptyNum-(((num 648*u 0)*u 3)*repeated (u 4) 2)))+
    (emptyNum-(((num 33156*u 0)*u 3)*u 4)))+
    ((num 12024*u 0)*u 3))+
    (emptyNum-(num 4212*repeated (u 1) 6)))+
    ((num 324*repeated (u 1) 5)*u 2))+
    ((((((((num 116964*repeated (u 1) 5)+
    (emptyNum-((num 26406*repeated (u 1) 4)*u 2)))+
    ((num 11016*repeated (u 1) 4)*u 4))+
    (emptyNum-(num 316062*repeated (u 1) 4)))+
    ((num 1944*repeated (u 1) 3)*repeated (u 2) 2))+
    (emptyNum-(((num 540*repeated (u 1) 3)*u 2)*u 4)))+
    ((num 85266*repeated (u 1) 3)*u 2))+
    (emptyNum-((num 90*repeated (u 1) 3)*repeated (u 3) 2))))+
    (((((((((emptyNum-((num 44496*repeated (u 1) 3)*u 4))+
    (num 226584*repeated (u 1) 3))+
    (emptyNum-((num 48*repeated (u 1) 2)*repeated (u 2) 3)))+
    (emptyNum-((num 7497*repeated (u 1) 2)*repeated (u 2) 2)))+
    (((num 6318*repeated (u 1) 2)*u 2)*u 4))+
    (emptyNum-((num 77202*repeated (u 1) 2)*u 2)))+
    ((num 2025*repeated (u 1) 2)*repeated (u 3) 2))+
    (emptyNum-((num 4860*repeated (u 1) 2)*u 5)))+
    (((((((((num 2916*repeated (u 1) 2)*repeated (u 4) 2)+
    ((num 24300*repeated (u 1) 2)*u 4))+
    (num 40764*repeated (u 1) 2))+
    ((num 237*u 1)*repeated (u 2) 3))+
    (emptyNum-(((num 270*u 1)*repeated (u 2) 2)*u 4)))+
    ((num 8172*u 1)*repeated (u 2) 2))+
    (emptyNum-(((num 225*u 1)*u 2)*repeated (u 3) 2)))+
    (((num 405*u 1)*u 2)*u 5))))+
    ((((((((((emptyNum-(((num 648*u 1)*u 2)*repeated (u 4) 2))+
    (emptyNum-(((num 9504*u 1)*u 2)*u 4)))+
    (emptyNum-((num 5148*u 1)*u 2)))+
    (emptyNum-(((num 216*u 1)*repeated (u 3) 2)*u 4)))+
    (emptyNum-((num 2340*u 1)*repeated (u 3) 2)))+
    ((num 8100*u 1)*u 5))+
    (emptyNum-((num 2268*u 1)*repeated (u 4) 2)))+
    ((num 7020*u 1)*u 4))+
    ((((((((emptyNum-(num 7068*u 1))+
    (emptyNum-(num 2*repeated (u 2) 4)))+
    ((num 12*repeated (u 2) 3)*u 4))+
    (emptyNum-(num 277*repeated (u 2) 3)))+
    ((num 6*repeated (u 2) 2)*repeated (u 3) 2))+
    ((num 666*repeated (u 2) 2)*u 4))+
    (num 141*repeated (u 2) 2))+
    ((num 195*u 2)*repeated (u 3) 2)))+
    (((((((((emptyNum-((num 1215*u 2)*u 5))+
    (emptyNum-((num 324*u 2)*repeated (u 4) 2)))+
    (emptyNum-((num 342*u 2)*u 4)))+
    ((num 81*u 2)*u 6))+
    (num 584*u 2))+
    (emptyNum-((num 756*repeated (u 3) 2)*u 4)))+
    (num 213*repeated (u 3) 2))+
    (num 486*u 5))+
    ((((emptyNum-(num 648*repeated (u 4) 3))+
    (num 810*repeated (u 4) 2))+
    (emptyNum-(num 12*u 4)))+
    num 202)))))

theorem cert6 : Expr.agrees 0 (num 81*(correctedExpr 6)) numerator6=true := by decide +kernel

theorem answer6 {K : Type} [Field K] [CharZero K] (x : ℕ → K) (hx : x 0^(0+1)=0)
    (h : Eight (base x) (x 6) (x 7)) :
    refinedCNum_6 (x 1) (x 2) (x 3) (x 4) (x 6) (x 5) (x 7) 0 0 0=0 := by
  have r : numerator6.read x=refinedCNum_6 (x 1) (x 2) (x 3) (x 4) (x 6) (x 5) (x 7) 0 0 0 := by
    simp only [numerator6,refinedCNum_6,repeated_read,Expr.read_sub,Expr.read_add,
      Expr.read_mul,num_read,map_ofNat,emptyNum_read,zero_sub,var_read x (by decide : 0<42),var_read x (by decide : 1<42),var_read x (by decide : 2<42),var_read x (by decide : 3<42),var_read x (by decide : 4<42),var_read x (by decide : 5<42),var_read x (by decide : 6<42)]
  rw [←r,←Expr.eq_of_agrees x hx cert6,Expr.read_mul]
  suffices z : (correctedExpr 6).read x=0 by rw [z,mul_zero]
  simp only [corrected_slot x hx]
  exact h.r6

#print axioms cert6
#print axioms answer6
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Tie
