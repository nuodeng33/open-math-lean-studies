import FirstPeakTieTargets
import BReflection.BalancedPoleModel

/-! Exact comparison with the integral numerators in the balanced pole certificate. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Tie
open Polynomial OrderedB BRowBridge
open MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 8500000
set_option maxRecDepth 48000

def repeated (p : Expr) : ℕ → Expr
  | 0 => num 1
  | n+1 => repeated p n*p
theorem repeated_read {K : Type} [Field K] [CharZero K] (x : ℕ → K) (p : Expr) (n : ℕ) :
    (repeated p n).read x=p.read x^n := by
  induction n with
  | zero => rw [repeated,num_read,map_one,pow_zero]
  | succ n ih => rw [repeated,Expr.read_mul,ih,pow_succ]

def numerator0 := (((((((((num 0-(num 330*repeated (u 0) 4))+
    ((num 180*repeated (u 0) 2)*repeated (u 1) 2))+
    (num 0-((num 1620*repeated (u 0) 2)*u 1)))+
    ((num 30*repeated (u 0) 2)*u 2))+
    (num 510*repeated (u 0) 2))+
    (num 120*repeated (u 1) 3))+
    (num 0-((num 6*repeated (u 1) 2)*u 2)))+
    (num 0-(num 300*repeated (u 1) 2)))+
    ((((((((num 18*u 1)*u 2)+
    (num 0-(num 36*u 1)))+
    repeated (u 2) 2)+
    (num 0-((num 6*u 2)*u 4)))+
    (num 4*u 2))+
    (num 0-repeated (u 3) 2))+
    num 10))

theorem cert0 : Expr.agrees 0 (num 3*(neutralExpr 6)) numerator0=true := by decide +kernel

theorem answer0 {K : Type} [Field K] [CharZero K] (x : ℕ → K) (hx : x 0^(0+1)=0)
    (h : Eight (base x) (x 6) (x 7)) :
    refinedCNum_0 (x 1) (x 2) (x 3) (x 4) (x 6) (x 5) (x 7) 0 0 0=0 := by
  have r : numerator0.read x=refinedCNum_0 (x 1) (x 2) (x 3) (x 4) (x 6) (x 5) (x 7) 0 0 0 := by
    simp only [numerator0,refinedCNum_0,repeated_read,Expr.read_sub,Expr.read_add,
      Expr.read_mul,num_read,map_ofNat,map_zero,zero_sub,var_read x (by decide : 0<42),var_read x (by decide : 1<42),var_read x (by decide : 2<42),var_read x (by decide : 3<42),var_read x (by decide : 4<42)]
  rw [←r,←Expr.eq_of_agrees x hx cert0,Expr.read_mul]
  suffices z : (neutralExpr 6).read x=0 by rw [z,mul_zero]
  simp only [neutral_slot x hx]
  exact h.r0

def emptyNum : Expr := .lit []
theorem emptyNum_read {K : Type} [Field K] [CharZero K] (x : ℕ → K) :
    emptyNum.read x=0 := rfl

def numerator1 := (((((((((emptyNum-(num 66*repeated (u 0) 5))+
    (emptyNum-((num 1560*repeated (u 0) 3)*u 1)))+
    ((num 40*repeated (u 0) 3)*u 2))+
    (num 2840*repeated (u 0) 3))+
    ((num 30*repeated (u 0) 2)*u 3))+
    ((num 120*u 0)*repeated (u 1) 3))+
    (emptyNum-((num 2340*u 0)*repeated (u 1) 2)))+
    (((num 240*u 0)*u 1)*u 2))+
    (((((((((num 2220*u 0)*u 1)+
    (emptyNum-((num 5*u 0)*repeated (u 2) 2)))+
    (emptyNum-((num 200*u 0)*u 2)))+
    (num 214*u 0))+
    (emptyNum-((num 6*repeated (u 1) 2)*u 3)))+
    ((num 18*u 1)*u 3))+
    (emptyNum-((num 6*u 3)*u 4)))+
    (num 4*u 3)))

theorem cert1 : Expr.agrees 0 (num 3*(neutralExpr 5)) numerator1=true := by decide +kernel

theorem answer1 {K : Type} [Field K] [CharZero K] (x : ℕ → K) (hx : x 0^(0+1)=0)
    (h : Eight (base x) (x 6) (x 7)) :
    refinedCNum_1 (x 1) (x 2) (x 3) (x 4) (x 6) (x 5) (x 7) 0 0 0=0 := by
  have r : numerator1.read x=refinedCNum_1 (x 1) (x 2) (x 3) (x 4) (x 6) (x 5) (x 7) 0 0 0 := by
    simp only [numerator1,refinedCNum_1,repeated_read,Expr.read_sub,Expr.read_add,
      Expr.read_mul,num_read,map_ofNat,emptyNum_read,zero_sub,var_read x (by decide : 0<42),var_read x (by decide : 1<42),var_read x (by decide : 2<42),var_read x (by decide : 3<42),var_read x (by decide : 4<42)]
  rw [←r,←Expr.eq_of_agrees x hx cert1,Expr.read_mul]
  suffices z : (neutralExpr 5).read x=0 by rw [z,mul_zero]
  simp only [neutral_slot x hx]
  exact h.r1

def numerator2 := ((((((((((num 1116*repeated (u 0) 5)+
    (num 0-((num 1140*repeated (u 0) 3)*repeated (u 1) 2)))+
    ((num 11280*repeated (u 0) 3)*u 1))+
    (num 0-((num 350*repeated (u 0) 3)*u 2)))+
    ((num 120*repeated (u 0) 3)*u 4))+
    (num 0-(num 7750*repeated (u 0) 3)))+
    (((num 120*repeated (u 0) 2)*u 1)*u 3))+
    (num 0-((num 450*repeated (u 0) 2)*u 3)))+
    ((((((((num 0-((num 1800*u 0)*repeated (u 1) 3))+
    (((num 102*u 0)*repeated (u 1) 2)*u 2))+
    ((num 8640*u 0)*repeated (u 1) 2))+
    (num 0-(((num 1026*u 0)*u 1)*u 2)))+
    (((num 720*u 0)*u 1)*u 4))+
    (num 0-((num 3564*u 0)*u 1)))+
    ((num 28*u 0)*repeated (u 2) 2))+
    (num 0-(((num 18*u 0)*u 2)*u 4))))+
    ((((((((((num 352*u 0)*u 2)+
    (num 0-((num 3*u 0)*repeated (u 3) 2)))+
    (num 0-((num 600*u 0)*u 4)))+
    (num 0-(num 320*u 0)))+
    ((num 102*repeated (u 1) 2)*u 3))+
    (num 0-(((num 6*u 1)*u 2)*u 3)))+
    (num 0-((num 146*u 1)*u 3)))+
    ((num 12*u 2)*u 3))+
    (num 0-((num 18*u 3)*u 4))))

theorem cert2 : Expr.agrees 0 (num 3*(neutralExpr 3)) numerator2=true := by decide +kernel

theorem answer2 {K : Type} [Field K] [CharZero K] (x : ℕ → K) (hx : x 0^(0+1)=0)
    (h : Eight (base x) (x 6) (x 7)) :
    refinedCNum_2 (x 1) (x 2) (x 3) (x 4) (x 6) (x 5) (x 7) 0 0 0=0 := by
  have r : numerator2.read x=refinedCNum_2 (x 1) (x 2) (x 3) (x 4) (x 6) (x 5) (x 7) 0 0 0 := by
    simp only [numerator2,refinedCNum_2,repeated_read,Expr.read_sub,Expr.read_add,
      Expr.read_mul,num_read,map_ofNat,map_zero,zero_sub,var_read x (by decide : 0<42),var_read x (by decide : 1<42),var_read x (by decide : 2<42),var_read x (by decide : 3<42),var_read x (by decide : 4<42)]
  rw [←r,←Expr.eq_of_agrees x hx cert2,Expr.read_mul]
  suffices z : (neutralExpr 3).read x=0 by rw [z,mul_zero]
  simp only [neutral_slot x hx]
  exact h.r2

def numerator3 := ((((((num 0-((num 120*repeated (u 0) 3)*u 1))+
    (num 540*repeated (u 0) 3))+
    (num 0-((num 360*u 0)*repeated (u 1) 2)))+
    ((num 600*u 0)*u 1))+
    (num 36*u 0))+
    ((num 2*u 2)*u 3))

theorem cert3 : Expr.agrees 0 (num 3*(P 7)) numerator3=true := by decide +kernel

theorem answer3 {K : Type} [Field K] [CharZero K] (x : ℕ → K) (hx : x 0^(0+1)=0)
    (h : Eight (base x) (x 6) (x 7)) :
    refinedCNum_3 (x 1) (x 2) (x 3) (x 4) (x 6) (x 5) (x 7) 0 0 0=0 := by
  have r : numerator3.read x=refinedCNum_3 (x 1) (x 2) (x 3) (x 4) (x 6) (x 5) (x 7) 0 0 0 := by
    simp only [numerator3,refinedCNum_3,repeated_read,Expr.read_sub,Expr.read_add,
      Expr.read_mul,num_read,map_ofNat,map_zero,zero_sub,var_read x (by decide : 0<42),var_read x (by decide : 1<42),var_read x (by decide : 2<42),var_read x (by decide : 3<42)]
  rw [←r,←Expr.eq_of_agrees x hx cert3,Expr.read_mul]
  suffices z : (P 7).read x=0 by rw [z,mul_zero]
  simp only [pslot x hx]
  exact h.r3

def numerator4 := ((((((((((num 108*repeated (u 0) 7)+
    ((num 20736*repeated (u 0) 5)*u 1))+
    (num 0-((num 198*repeated (u 0) 5)*u 2)))+
    (num 0-(num 65196*repeated (u 0) 5)))+
    (num 0-((num 990*repeated (u 0) 4)*u 3)))+
    (num 0-((num 5400*repeated (u 0) 3)*repeated (u 1) 3)))+
    ((num 97740*repeated (u 0) 3)*repeated (u 1) 2))+
    (num 0-(((num 5040*repeated (u 0) 3)*u 1)*u 2)))+
    (((((((((((num 1080*repeated (u 0) 3)*u 1)*u 4)+
    (num 0-((num 174780*repeated (u 0) 3)*u 1)))+
    ((num 60*repeated (u 0) 3)*repeated (u 2) 2))+
    ((num 10140*repeated (u 0) 3)*u 2))+
    (num 0-((num 4860*repeated (u 0) 3)*u 4)))+
    (num 600*repeated (u 0) 3))+
    (((num 540*repeated (u 0) 2)*repeated (u 1) 2)*u 3))+
    (num 0-(((num 4860*repeated (u 0) 2)*u 1)*u 3)))+
    ((((((((((num 90*repeated (u 0) 2)*u 2)*u 3)+
    ((num 1530*repeated (u 0) 2)*u 3))+
    (num 0-((num 6480*u 0)*repeated (u 1) 4)))+
    (((num 360*u 0)*repeated (u 1) 3)*u 2))+
    ((num 54720*u 0)*repeated (u 1) 3))+
    (num 0-(((num 8100*u 0)*repeated (u 1) 2)*u 2)))+
    (((num 3240*u 0)*repeated (u 1) 2)*u 4))+
    (num 0-((num 53460*u 0)*repeated (u 1) 2)))))+
    (((((((((((num 360*u 0)*u 1)*repeated (u 2) 2)+
    (((num 8460*u 0)*u 1)*u 2))+
    (num 0-(((num 5400*u 0)*u 1)*u 4)))+
    (num 0-((num 9900*u 0)*u 1)))+
    (num 0-((num 5*u 0)*repeated (u 2) 3)))+
    (num 0-((num 300*u 0)*repeated (u 2) 2)))+
    ((num 750*u 0)*u 2))+
    (num 0-((num 1080*u 0)*u 5)))+
    (((((((((num 0-((num 324*u 0)*u 4))+
    (num 1580*u 0))+
    ((num 360*repeated (u 1) 3)*u 3))+
    (num 0-(((num 18*repeated (u 1) 2)*u 2)*u 3)))+
    (num 0-((num 900*repeated (u 1) 2)*u 3)))+
    (((num 54*u 1)*u 2)*u 3))+
    (num 0-((num 108*u 1)*u 3)))+
    ((num 3*repeated (u 2) 2)*u 3))+
    ((((num 0-(((num 18*u 2)*u 3)*u 4))+
    ((num 12*u 2)*u 3))+
    (num 0-repeated (u 3) 3))+
    (num 30*u 3)))))

theorem cert4 : Expr.agrees 0 (num 27*(row 11-u 5*hExpr)) numerator4=true := by decide +kernel

theorem answer4 {K : Type} [Field K] [CharZero K] (x : ℕ → K) (hx : x 0^(0+1)=0)
    (h : Eight (base x) (x 6) (x 7)) :
    refinedCNum_4 (x 1) (x 2) (x 3) (x 4) (x 6) (x 5) (x 7) 0 0 0=0 := by
  have r : numerator4.read x=refinedCNum_4 (x 1) (x 2) (x 3) (x 4) (x 6) (x 5) (x 7) 0 0 0 := by
    simp only [numerator4,refinedCNum_4,repeated_read,Expr.read_sub,Expr.read_add,
      Expr.read_mul,num_read,map_ofNat,map_zero,zero_sub,var_read x (by decide : 0<42),var_read x (by decide : 1<42),var_read x (by decide : 2<42),var_read x (by decide : 3<42),var_read x (by decide : 4<42),var_read x (by decide : 5<42)]
  rw [←r,←Expr.eq_of_agrees x hx cert4,Expr.read_mul]
  suffices z : (row 11-u 5*hExpr).read x=0 by rw [z,mul_zero]
  simp only [row_eq x hx,hslot x hx,var_read x (by decide : 5<42),Expr.read_sub,Expr.read_mul]
  exact h.r4

#print axioms cert0
#print axioms answer0
#print axioms cert1
#print axioms answer1
#print axioms cert2
#print axioms answer2
#print axioms cert3
#print axioms answer3
#print axioms cert4
#print axioms answer4
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Tie
