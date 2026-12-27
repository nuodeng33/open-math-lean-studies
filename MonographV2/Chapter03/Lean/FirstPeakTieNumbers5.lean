import FirstPeakTieNumbers4

/-! Exact comparison with the integral numerators in the balanced pole certificate. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Tie
open Polynomial OrderedB BRowBridge
open MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 8500000
set_option maxRecDepth 48000

def numerator5 := ((((((((((((num 52488*repeated (u 0) 7)*u 1)+
    (emptyNum-(num 430920*repeated (u 0) 7)))+
    (emptyNum-((num 3996*repeated (u 0) 6)*u 3)))+
    ((num 933120*repeated (u 0) 5)*repeated (u 1) 2))+
    (emptyNum-(((num 23976*repeated (u 0) 5)*u 1)*u 2)))+
    (emptyNum-((num 4805892*repeated (u 0) 5)*u 1)))+
    ((num 134784*repeated (u 0) 5)*u 2))+
    (emptyNum-((num 23328*repeated (u 0) 5)*u 4)))+
    (((((((((num 3321324*repeated (u 0) 5)+
    (emptyNum-(((num 71280*repeated (u 0) 4)*u 1)*u 3)))+
    (((num 1620*repeated (u 0) 4)*u 2)*u 3))+
    ((num 108540*repeated (u 0) 4)*u 3))+
    (emptyNum-((num 76140*repeated (u 0) 3)*repeated (u 1) 4)))+
    ((num 2533680*repeated (u 0) 3)*repeated (u 1) 3))+
    (emptyNum-(((num 187920*repeated (u 0) 3)*repeated (u 1) 2)*u 2)))+
    (((num 9720*repeated (u 0) 3)*repeated (u 1) 2)*u 4))+
    ((((((((emptyNum-((num 8006040*repeated (u 0) 3)*repeated (u 1) 2))+
    (((num 3240*repeated (u 0) 3)*u 1)*repeated (u 2) 2))+
    (((num 798660*repeated (u 0) 3)*u 1)*u 2))+
    (emptyNum-(((num 165240*repeated (u 0) 3)*u 1)*u 4)))+
    ((num 4139100*repeated (u 0) 3)*u 1))+
    (emptyNum-((num 12150*repeated (u 0) 3)*repeated (u 2) 2)))+
    (emptyNum-((num 463968*repeated (u 0) 3)*u 2)))+
    ((num 540*repeated (u 0) 3)*repeated (u 3) 2))))+
    (((((((((emptyNum-((num 1620*repeated (u 0) 3)*u 5))+
    ((num 1620*repeated (u 0) 3)*repeated (u 4) 2))+
    ((num 97200*repeated (u 0) 3)*u 4))+
    (num 239760*repeated (u 0) 3))+
    (((num 5400*repeated (u 0) 2)*repeated (u 1) 3)*u 3))+
    (emptyNum-(((num 192780*repeated (u 0) 2)*repeated (u 1) 2)*u 3)))+
    ((((num 12150*repeated (u 0) 2)*u 1)*u 2)*u 3))+
    ((((num 3240*repeated (u 0) 2)*u 1)*u 3)*u 4))+
    (((((((((((num 283500*repeated (u 0) 2)*u 1)*u 3)+
    (emptyNum-(((num 180*repeated (u 0) 2)*repeated (u 2) 2)*u 3)))+
    (emptyNum-(((num 16650*repeated (u 0) 2)*u 2)*u 3)))+
    (emptyNum-(((num 8100*repeated (u 0) 2)*u 3)*u 4)))+
    (emptyNum-((num 80424*repeated (u 0) 2)*u 3)))+
    (emptyNum-((num 66744*u 0)*repeated (u 1) 5)))+
    (((num 3672*u 0)*repeated (u 1) 4)*u 2))+
    ((num 813780*u 0)*repeated (u 1) 4))+
    ((((((((emptyNum-(((num 135432*u 0)*repeated (u 1) 3)*u 2))+
    (((num 32400*u 0)*repeated (u 1) 3)*u 4))+
    (emptyNum-((num 1476144*u 0)*repeated (u 1) 3)))+
    (((num 6696*u 0)*repeated (u 1) 2)*repeated (u 2) 2))+
    ((((num 1944*u 0)*repeated (u 1) 2)*u 2)*u 4))+
    (((num 320652*u 0)*repeated (u 1) 2)*u 2))+
    (((num 324*u 0)*repeated (u 1) 2)*repeated (u 3) 2))+
    (emptyNum-(((num 106920*u 0)*repeated (u 1) 2)*u 4))))))+
    (((((((((((num 444096*u 0)*repeated (u 1) 2)+
    (emptyNum-(((num 120*u 0)*u 1)*repeated (u 2) 3)))+
    (emptyNum-(((num 18108*u 0)*u 1)*repeated (u 2) 2)))+
    ((((num 7128*u 0)*u 1)*u 2)*u 4))+
    (emptyNum-(((num 160848*u 0)*u 1)*u 2)))+
    (((num 4428*u 0)*u 1)*repeated (u 3) 2))+
    (emptyNum-(((num 9720*u 0)*u 1)*u 5)))+
    (((num 9720*u 0)*u 1)*repeated (u 4) 2))+
    (((((((((((num 31752*u 0)*u 1)*u 4)+
    ((num 74424*u 0)*u 1))+
    ((num 192*u 0)*repeated (u 2) 3))+
    (((num 216*u 0)*repeated (u 2) 2)*u 4))+
    ((num 10764*u 0)*repeated (u 2) 2))+
    (emptyNum-(((num 144*u 0)*u 2)*repeated (u 3) 2)))+
    (emptyNum-(((num 648*u 0)*u 2)*repeated (u 4) 2)))+
    (emptyNum-(((num 16956*u 0)*u 2)*u 4)))+
    ((((((((emptyNum-((num 3312*u 0)*u 2))+
    (emptyNum-(((num 216*u 0)*repeated (u 3) 2)*u 4)))+
    (emptyNum-((num 5526*u 0)*repeated (u 3) 2)))+
    ((num 8100*u 0)*u 5))+
    (emptyNum-((num 8100*u 0)*repeated (u 4) 2)))+
    ((num 11880*u 0)*u 4))+
    (num 2076*u 0))+
    ((num 3672*repeated (u 1) 4)*u 3))))+
    (((((((((emptyNum-(((num 180*repeated (u 1) 3)*u 2)*u 3))+
    (emptyNum-((num 14832*repeated (u 1) 3)*u 3)))+
    (((num 2106*repeated (u 1) 2)*u 2)*u 3))+
    (((num 1944*repeated (u 1) 2)*u 3)*u 4))+
    ((num 8100*repeated (u 1) 2)*u 3))+
    (emptyNum-(((num 90*u 1)*repeated (u 2) 2)*u 3)))+
    (emptyNum-((((num 432*u 1)*u 2)*u 3)*u 4)))+
    (emptyNum-(((num 3168*u 1)*u 2)*u 3)))+
    (((((((((emptyNum-((num 24*u 1)*repeated (u 3) 3))+
    (emptyNum-(((num 1512*u 1)*u 3)*u 4)))+
    ((num 2340*u 1)*u 3))+
    ((num 4*repeated (u 2) 3)*u 3))+
    ((num 222*repeated (u 2) 2)*u 3))+
    (emptyNum-(((num 216*u 2)*u 3)*u 4)))+
    (emptyNum-((num 114*u 2)*u 3)))+
    (emptyNum-(num 84*repeated (u 3) 3)))+
    (((emptyNum-((num 648*u 3)*repeated (u 4) 2))+
    ((num 540*u 3)*u 4))+
    (emptyNum-(num 4*u 3)))))))

theorem cert5 : Expr.agrees 0 (num 81*(seventhExpr+u 5*jExpr)) numerator5=true := by decide +kernel

theorem answer5 {K : Type} [Field K] [CharZero K] (x : ℕ → K) (hx : x 0^(0+1)=0)
    (h : Eight (base x) (x 6) (x 7)) :
    refinedCNum_5 (x 1) (x 2) (x 3) (x 4) (x 6) (x 5) (x 7) 0 0 0=0 := by
  have r : numerator5.read x=refinedCNum_5 (x 1) (x 2) (x 3) (x 4) (x 6) (x 5) (x 7) 0 0 0 := by
    simp only [numerator5,refinedCNum_5,repeated_read,Expr.read_sub,Expr.read_add,
      Expr.read_mul,num_read,map_ofNat,emptyNum_read,zero_sub,var_read x (by decide : 0<42),var_read x (by decide : 1<42),var_read x (by decide : 2<42),var_read x (by decide : 3<42),var_read x (by decide : 4<42),var_read x (by decide : 5<42)]
  rw [←r,←Expr.eq_of_agrees x hx cert5,Expr.read_mul]
  suffices z : (seventhExpr+u 5*jExpr).read x=0 by rw [z,mul_zero]
  simp only [sslot x hx,jslot x hx,var_read x (by decide : 5<42),Expr.read_add,Expr.read_mul]
  exact h.r5

#print axioms cert5
#print axioms answer5
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Tie
