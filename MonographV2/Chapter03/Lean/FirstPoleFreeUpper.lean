import FirstPoleWideFront
import FirstPolePrefix

/-! Eliminating the first coefficient of V by combining target degrees twenty-three and twenty-five. This identity is exact before choosing the scale. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Linear
variable {T Y V W P L O : K[X]}

def bHead (a c k : K) := -3*(2*a^2+15*a*k+2*c+42*k^2)
def ellHead (a c k m : K) := -19*a^2-50*a*k+6*c+8*m-97*k^2
def hHead (a c k m : K) := -3*(3*a^2+4*a*k-2*c-2*m+3*k^2)

def oddCombination (V W L P : K[X]) :=
  let a := V.coeff 6
  let b := V.coeff 5
  let c := V.coeff 4
  let k := W.coeff 2
  let l := W.coeff 1
  let m := W.coeff 0
  let d := V.coeff 2-c*k+k^3
  let h := adjustedH V W
  P.coeff 11+2*adjustedJ W L+h*hHead a c k m+
    (a-2*k)*(b*bHead a c k+l*ellHead a c k m)+
    (b+l)*(6*d+4*L.coeff 6)-91*k^3*(3*b+2*l)+b^3+6*b^2*l+3*b*l^2

theorem high_combination (ht : Centered T 12)
    (hv : Centered V 8) (hw : Centered W 4) (hl : L.natDegree≤6)
    (hp : P.natDegree≤11) (ho : O.natDegree≤11)
    (et : T=L+V*W) (hy : O+T*P+T*T*V=Y) :
    Y.coeff 23-2*(V.coeff 6+W.coeff 2)*Y.coeff 25=oddCombination V W L P := by
  have tv : (T*T).natDegree≤24 := natDegree_mul_le.trans (Nat.add_le_add ht.degree.le ht.degree.le)
  have tp : (T*P).natDegree≤23 := natDegree_mul_le.trans (Nat.add_le_add ht.degree.le hp)
  have y25 : Y.coeff 25=0+(T*T).coeff 17*V.coeff 8+(T*T).coeff 18*V.coeff 7+(T*T).coeff 19*V.coeff 6+(T*T).coeff 20*V.coeff 5+(T*T).coeff 21*V.coeff 4+(T*T).coeff 22*V.coeff 3+(T*T).coeff 23*V.coeff 2+(T*T).coeff 24*V.coeff 1 := by
    rw [←hy,coeff_add,coeff_add,coeff_eq_zero_above ho (by decide : 11<25),
      coeff_eq_zero_above tp (by decide : 23<25),zero_add,zero_add]
    exact Six.coeff_window tv hv.degree.le 25 (by decide)
  have y23 : Y.coeff 23=P.coeff 11+(0+(T*T).coeff 15*V.coeff 8+(T*T).coeff 16*V.coeff 7+(T*T).coeff 17*V.coeff 6+(T*T).coeff 18*V.coeff 5+(T*T).coeff 19*V.coeff 4+(T*T).coeff 20*V.coeff 3+(T*T).coeff 21*V.coeff 2+(T*T).coeff 22*V.coeff 1+(T*T).coeff 23*V.coeff 0) := by
    have t : (T*P).coeff 23=0+T.coeff 12*P.coeff 11 := Six.coeff_window ht.degree.le hp 23 (by decide)
    rw [←hy,coeff_add,coeff_add,coeff_eq_zero_above ho (by decide : 11<23),
      zero_add,t,zero_add,ht.top,one_mul]
    exact congrArg (P.coeff 11 + ·) (Six.coeff_window tv hv.degree.le 23 (by decide))
  have c15 : (T*T).coeff 15=0+T.coeff 3*T.coeff 12+T.coeff 4*T.coeff 11+T.coeff 5*T.coeff 10+T.coeff 6*T.coeff 9+T.coeff 7*T.coeff 8+T.coeff 8*T.coeff 7+T.coeff 9*T.coeff 6+T.coeff 10*T.coeff 5+T.coeff 11*T.coeff 4+T.coeff 12*T.coeff 3 :=
    Six.coeff_window ht.degree.le ht.degree.le 15 (by decide)
  have c16 : (T*T).coeff 16=0+T.coeff 4*T.coeff 12+T.coeff 5*T.coeff 11+T.coeff 6*T.coeff 10+T.coeff 7*T.coeff 9+T.coeff 8*T.coeff 8+T.coeff 9*T.coeff 7+T.coeff 10*T.coeff 6+T.coeff 11*T.coeff 5+T.coeff 12*T.coeff 4 :=
    Six.coeff_window ht.degree.le ht.degree.le 16 (by decide)
  have c17 : (T*T).coeff 17=0+T.coeff 5*T.coeff 12+T.coeff 6*T.coeff 11+T.coeff 7*T.coeff 10+T.coeff 8*T.coeff 9+T.coeff 9*T.coeff 8+T.coeff 10*T.coeff 7+T.coeff 11*T.coeff 6+T.coeff 12*T.coeff 5 :=
    Six.coeff_window ht.degree.le ht.degree.le 17 (by decide)
  have c18 : (T*T).coeff 18=0+T.coeff 6*T.coeff 12+T.coeff 7*T.coeff 11+T.coeff 8*T.coeff 10+T.coeff 9*T.coeff 9+T.coeff 10*T.coeff 8+T.coeff 11*T.coeff 7+T.coeff 12*T.coeff 6 :=
    Six.coeff_window ht.degree.le ht.degree.le 18 (by decide)
  have c19 : (T*T).coeff 19=0+T.coeff 7*T.coeff 12+T.coeff 8*T.coeff 11+T.coeff 9*T.coeff 10+T.coeff 10*T.coeff 9+T.coeff 11*T.coeff 8+T.coeff 12*T.coeff 7 :=
    Six.coeff_window ht.degree.le ht.degree.le 19 (by decide)
  have c20 : (T*T).coeff 20=0+T.coeff 8*T.coeff 12+T.coeff 9*T.coeff 11+T.coeff 10*T.coeff 10+T.coeff 11*T.coeff 9+T.coeff 12*T.coeff 8 :=
    Six.coeff_window ht.degree.le ht.degree.le 20 (by decide)
  have c21 : (T*T).coeff 21=0+T.coeff 9*T.coeff 12+T.coeff 10*T.coeff 11+T.coeff 11*T.coeff 10+T.coeff 12*T.coeff 9 :=
    Six.coeff_window ht.degree.le ht.degree.le 21 (by decide)
  have c22 : (T*T).coeff 22=0+T.coeff 10*T.coeff 12+T.coeff 11*T.coeff 11+T.coeff 12*T.coeff 10 :=
    Six.coeff_window ht.degree.le ht.degree.le 22 (by decide)
  have c23 : (T*T).coeff 23=0+T.coeff 11*T.coeff 12+T.coeff 12*T.coeff 11 :=
    Six.coeff_window ht.degree.le ht.degree.le 23 (by decide)
  have c24 : (T*T).coeff 24=0+T.coeff 12*T.coeff 12 :=
    Six.coeff_window ht.degree.le ht.degree.le 24 (by decide)
  have t3 : T.coeff 3=L.coeff 3+(0+V.coeff 0*W.coeff 3+V.coeff 1*W.coeff 2+V.coeff 2*W.coeff 1+V.coeff 3*W.coeff 0) := by
    rw [et,coeff_add]
    exact congrArg (L.coeff 3 + ·) (Six.coeff_window hv.degree.le hw.degree.le 3 (by decide))
  have t5 : T.coeff 5=L.coeff 5+(0+V.coeff 1*W.coeff 4+V.coeff 2*W.coeff 3+V.coeff 3*W.coeff 2+V.coeff 4*W.coeff 1+V.coeff 5*W.coeff 0) := by
    rw [et,coeff_add]
    exact congrArg (L.coeff 5 + ·) (Six.coeff_window hv.degree.le hw.degree.le 5 (by decide))
  have t6 : T.coeff 6=L.coeff 6+(0+V.coeff 2*W.coeff 4+V.coeff 3*W.coeff 3+V.coeff 4*W.coeff 2+V.coeff 5*W.coeff 1+V.coeff 6*W.coeff 0) := by
    rw [et,coeff_add]
    exact congrArg (L.coeff 6 + ·) (Six.coeff_window hv.degree.le hw.degree.le 6 (by decide))
  have t7 : T.coeff 7=L.coeff 7+(0+V.coeff 3*W.coeff 4+V.coeff 4*W.coeff 3+V.coeff 5*W.coeff 2+V.coeff 6*W.coeff 1+V.coeff 7*W.coeff 0) := by
    rw [et,coeff_add]
    exact congrArg (L.coeff 7 + ·) (Six.coeff_window hv.degree.le hw.degree.le 7 (by decide))
  have t8 : T.coeff 8=L.coeff 8+(0+V.coeff 4*W.coeff 4+V.coeff 5*W.coeff 3+V.coeff 6*W.coeff 2+V.coeff 7*W.coeff 1+V.coeff 8*W.coeff 0) := by
    rw [et,coeff_add]
    exact congrArg (L.coeff 8 + ·) (Six.coeff_window hv.degree.le hw.degree.le 8 (by decide))
  have t9 : T.coeff 9=L.coeff 9+(0+V.coeff 5*W.coeff 4+V.coeff 6*W.coeff 3+V.coeff 7*W.coeff 2+V.coeff 8*W.coeff 1) := by
    rw [et,coeff_add]
    exact congrArg (L.coeff 9 + ·) (Six.coeff_window hv.degree.le hw.degree.le 9 (by decide))
  have t10 : T.coeff 10=L.coeff 10+(0+V.coeff 6*W.coeff 4+V.coeff 7*W.coeff 3+V.coeff 8*W.coeff 2) := by
    rw [et,coeff_add]
    exact congrArg (L.coeff 10 + ·) (Six.coeff_window hv.degree.le hw.degree.le 10 (by decide))
  rw [y25,y23]
  simp only [c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,ht.top,
    show T.coeff 11=0 from ht.prev (by decide),hv.top,show V.coeff 7=0 from hv.prev (by decide),
    zero_mul,mul_zero,add_zero,zero_add,one_mul,mul_one]
  simp only [t3,t5,t6,t7,t8,t9,t10,hv.top,show V.coeff 7=0 from hv.prev (by decide),
    hw.top,show W.coeff 3=0 from hw.prev (by decide),
    coeff_eq_zero_above hl (by decide : 6<7),coeff_eq_zero_above hl (by decide : 6<8),
    coeff_eq_zero_above hl (by decide : 6<9),coeff_eq_zero_above hl (by decide : 6<10),
    zero_mul,mul_zero,add_zero,zero_add,one_mul,mul_one]
  unfold oddCombination adjustedH adjustedJ bHead ellHead hHead
  ring

#print axioms high_combination
end Linear
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
