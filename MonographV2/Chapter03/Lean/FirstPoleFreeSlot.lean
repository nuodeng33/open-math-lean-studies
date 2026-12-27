import FirstPoleFreeUpper
import FirstPoleFreeDef

/-! The odd rows in degrees 25, 23, 21 and 19. A linear combination removes the two lowest odd entries before taking residues. In particular the quadratic contribution of the adjusted cubic is retained. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 23500000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Horizontal

def n23 {R : Type} [CommRing R] (a c m k : R) :=
  -3*a^2-2*a*k+2*c+m-k^2

def n25 {R : Type} [CommRing R] (a b c d f m k l : R) :=
  -12*a^3-9*a^2*k+18*a*c+6*a*m-6*a*k^2-3*b^2-12*b*l+6*c*k
    -6*d-4*f+6*m*k-3*k^3-3*l^2

def nH {R : Type} [CommRing R] (a b c d e f i m k l : R) :=
  -15*a^4-12*a^3*k+36*a^2*c+9*a^2*m-9*a^2*k^2-12*a*b^2
    -30*a*b*l+18*a*c*k-18*a*d-12*a*f+12*a*m*k-6*a*k^3+6*a*l^2
    +3*b^2*k-24*b*k*l-9*c^2-6*c*m+6*c*k^2-6*d*k+6*e-8*f*k
    +4*i-3*m^2+9*m*k^2-3*k^4-33*k*l^2

def nY {R : Type} [CommRing R] (b c d f g i m u k l : R) :=
  -2043*b^2*c-1290*b^2*m-14085*b^2*k^2-7884*b*c*l-24*b*g
    -5736*b*m*l-56628*b*k^2*l+4608*c^2*k-4608*c*d-3072*c*f
    +1536*c*m*k+162816*c*k^3-2364*c*l^2-1536*d*m-27648*d*k^2
    -1984*f*m-17472*f*k^2-912*g*l-960*i*k+68352*m*k^3-648*m*l^2
    +960*u-446976*k^5-13764*k^2*l^2

def nB {R : Type} [CommRing R] (a b c d e f i m k : R) :=
  -12*a^4-78*a^3*k+12*a^2*c+6*a^2*m-198*a^2*k^2+132*a*c*k
    +45*a*m*k-426*a*k^3-26*b^2*k+18*c^2+6*c*m+312*c*k^2
    -48*d*k-6*e-28*f*k-4*i+126*m*k^2-870*k^4

def nL {R : Type} [CommRing R] (a b c d e f i m k l : R) :=
  -33*a^4-72*a^3*k+68*a^2*c+19*a^2*m-147*a^2*k^2-24*a*b^2
    -60*a*b*l+118*a*c*k-30*a*d-20*a*f+50*a*m*k-294*a*k^3
    -6*a*l^2-111*b^2*k-114*b*k*l-3*c^2-6*c*m+218*c*k^2-42*d*k
    +6*e-32*f*k+4*i-5*m^2+99*m*k^2-585*k^4-39*k*l^2

def jY {R : Type} [CommRing R] (b c d f k l : R) :=
  87*b^2+444*b*l-576*c*k+576*d+384*f-22720*k^3-20*l^2

def vB {R : Type} [CommRing R] (a c m k : R) :=
  3*a^2+18*a*k+6*c+6*m+9*k^2

def vL {R : Type} [CommRing R] (a c m k : R) :=
  12*a^2+6*c+2*m-12*k^2

def vH {R : Type} [CommRing R] (a k : R) :=
  6*a+6*k

section
open Linear
variable {T Y V W L P O : K[X]}

def jProjection (V W : K[X]) (f : K) :=
  let b := V.coeff 5
  let k := W.coeff 2
  let l := W.coeff 1
  jY b (V.coeff 4) (V.coeff 2) f k l

theorem pair_projection (e : Y.coeff 23-2*(V.coeff 6+W.coeff 2)*Y.coeff 25=
      oddCombination V W L P) :
    let a := V.coeff 6
    let b := V.coeff 5
    let c := V.coeff 4
    let k := W.coeff 2
    let l := W.coeff 1
    let m := W.coeff 0
    let f := L.coeff 6
    let y := lambdaCol V W
    let d := V.coeff 2-c*k+k^3
    256*(Y.coeff 23-2*(a+k)*Y.coeff 25)=
      256*(P.coeff 11+2*adjustedJ W L)-y*(192*d+128*f+5*y^2)+
      256*adjustedH V W*hHead a c k m+(3*b+2*l)*jProjection V W f+
      256*kCol V W*(b*bHead a c k+l*ellHead a c k m) := by
  dsimp only
  rw [e]
  unfold oddCombination jProjection jY kCol lambdaCol
  dsimp only
  ring

def yChannel (Y V W L : K[X]) :=
  768*(Y.coeff 19-(2*V.coeff 6+W.coeff 2)*Y.coeff 21-
     n23 (V.coeff 6) (V.coeff 4) (W.coeff 0) (W.coeff 2)*Y.coeff 23)+
  256*n25 (V.coeff 6) (V.coeff 5) (V.coeff 4) (V.coeff 2) (L.coeff 6) (W.coeff 0) (W.coeff 2) (W.coeff 1)*Y.coeff 25

def highRemainder (V W L : K[X]) :=
  let b := V.coeff 5
  let l := W.coeff 1
  let h := adjustedH V W
  768*h*(nH (V.coeff 6) (V.coeff 5) (V.coeff 4) (V.coeff 2) (V.coeff 0) (L.coeff 6) (L.coeff 4) (W.coeff 0) (W.coeff 2) (W.coeff 1)+3*h*(b+2*l))+
  (3*b+2*l)*nY (V.coeff 5) (V.coeff 4) (V.coeff 2) (L.coeff 6) (L.coeff 5) (L.coeff 4) (W.coeff 0) (L.coeff 2) (W.coeff 2) (W.coeff 1)+
  768*kCol V W*(b*nB (V.coeff 6) (V.coeff 5) (V.coeff 4) (V.coeff 2) (V.coeff 0) (L.coeff 6) (L.coeff 4) (W.coeff 0) (W.coeff 2)+
      l*nL (V.coeff 6) (V.coeff 5) (V.coeff 4) (V.coeff 2) (V.coeff 0) (L.coeff 6) (L.coeff 4) (W.coeff 0) (W.coeff 2) (W.coeff 1))

def highBase (V W L : K[X]) :=
  let k := W.coeff 2
  let m := W.coeff 0
  let a := L.coeff 2-k*L.coeff 4
  let y := lambdaCol V W
  y*(192*(a+(k^2-m)*L.coeff 6)+15*y^2*(-V.coeff 4+2*m+k^2))+
    72*L.coeff 5*y^2

def coefficientOne (V W L : K[X]) :=
  V.coeff 5*vB (V.coeff 6) (V.coeff 4) (W.coeff 0) (W.coeff 2)+
    W.coeff 1*vL (V.coeff 6) (V.coeff 4) (W.coeff 0) (W.coeff 2)+
    adjustedH V W*vH (V.coeff 6) (W.coeff 2)+2*L.coeff 5+3*V.coeff 1

#print axioms pair_projection

theorem upper_slots (ht : Centered T 12) (hv : Centered V 8) (hw : Centered W 4)
    (hl : L.natDegree≤6) (hp : P.natDegree≤11) (ho : O.natDegree≤11)
    (et : T=L+V*W) (hy : O+T*P+T*T*V=Y)
    (p10 : P.coeff 10=0) (p9 : P.coeff 9=V.coeff 6*P.coeff 11) :
    Y.coeff 25=coefficientOne V W L ∧
    yChannel Y V W L=highRemainder V W L+highBase V W L-512*L.coeff 5*L.coeff 6-
      768*adjustedN V P := by
  have tv : (T*T).natDegree≤24 := natDegree_mul_le.trans (Nat.add_le_add ht.degree.le ht.degree.le)
  have tp : (T*P).natDegree≤23 := natDegree_mul_le.trans (Nat.add_le_add ht.degree.le hp)
  have y25 : Y.coeff 25=0+(T*T).coeff 17*V.coeff 8+(T*T).coeff 18*V.coeff 7+(T*T).coeff 19*V.coeff 6+(T*T).coeff 20*V.coeff 5+(T*T).coeff 21*V.coeff 4+(T*T).coeff 22*V.coeff 3+(T*T).coeff 23*V.coeff 2+(T*T).coeff 24*V.coeff 1 := by
    rw [←hy,coeff_add,coeff_add,coeff_eq_zero_above ho (by decide : 11<25),
      coeff_eq_zero_above tp (by decide : 23<25),zero_add,zero_add]
    exact Six.coeff_window tv hv.degree.le 25 (by decide)
  have y23 : Y.coeff 23=(0+T.coeff 12*P.coeff 11)+(0+(T*T).coeff 15*V.coeff 8+(T*T).coeff 16*V.coeff 7+(T*T).coeff 17*V.coeff 6+(T*T).coeff 18*V.coeff 5+(T*T).coeff 19*V.coeff 4+(T*T).coeff 20*V.coeff 3+(T*T).coeff 21*V.coeff 2+(T*T).coeff 22*V.coeff 1+(T*T).coeff 23*V.coeff 0) := by
    have t : (T*P).coeff 23=0+T.coeff 12*P.coeff 11 := Six.coeff_window ht.degree.le hp 23 (by decide)
    rw [←hy,coeff_add,coeff_add,coeff_eq_zero_above ho (by decide : 11<23),zero_add,t]
    exact congrArg ((0+T.coeff 12*P.coeff 11) + ·) (Six.coeff_window tv hv.degree.le 23 (by decide))
  have y21 : Y.coeff 21=(0+T.coeff 10*P.coeff 11+T.coeff 11*P.coeff 10+T.coeff 12*P.coeff 9)+(0+(T*T).coeff 13*V.coeff 8+(T*T).coeff 14*V.coeff 7+(T*T).coeff 15*V.coeff 6+(T*T).coeff 16*V.coeff 5+(T*T).coeff 17*V.coeff 4+(T*T).coeff 18*V.coeff 3+(T*T).coeff 19*V.coeff 2+(T*T).coeff 20*V.coeff 1+(T*T).coeff 21*V.coeff 0) := by
    have t : (T*P).coeff 21=0+T.coeff 10*P.coeff 11+T.coeff 11*P.coeff 10+T.coeff 12*P.coeff 9 := Six.coeff_window ht.degree.le hp 21 (by decide)
    rw [←hy,coeff_add,coeff_add,coeff_eq_zero_above ho (by decide : 11<21),zero_add,t]
    exact congrArg ((0+T.coeff 10*P.coeff 11+T.coeff 11*P.coeff 10+T.coeff 12*P.coeff 9) + ·) (Six.coeff_window tv hv.degree.le 21 (by decide))
  have y19 : Y.coeff 19=(0+T.coeff 8*P.coeff 11+T.coeff 9*P.coeff 10+T.coeff 10*P.coeff 9+T.coeff 11*P.coeff 8+T.coeff 12*P.coeff 7)+(0+(T*T).coeff 11*V.coeff 8+(T*T).coeff 12*V.coeff 7+(T*T).coeff 13*V.coeff 6+(T*T).coeff 14*V.coeff 5+(T*T).coeff 15*V.coeff 4+(T*T).coeff 16*V.coeff 3+(T*T).coeff 17*V.coeff 2+(T*T).coeff 18*V.coeff 1+(T*T).coeff 19*V.coeff 0) := by
    have t : (T*P).coeff 19=0+T.coeff 8*P.coeff 11+T.coeff 9*P.coeff 10+T.coeff 10*P.coeff 9+T.coeff 11*P.coeff 8+T.coeff 12*P.coeff 7 := Six.coeff_window ht.degree.le hp 19 (by decide)
    rw [←hy,coeff_add,coeff_add,coeff_eq_zero_above ho (by decide : 11<19),zero_add,t]
    exact congrArg ((0+T.coeff 8*P.coeff 11+T.coeff 9*P.coeff 10+T.coeff 10*P.coeff 9+T.coeff 11*P.coeff 8+T.coeff 12*P.coeff 7) + ·) (Six.coeff_window tv hv.degree.le 19 (by decide))
  have c11 : (T*T).coeff 11=0+T.coeff 0*T.coeff 11+T.coeff 1*T.coeff 10+T.coeff 2*T.coeff 9+T.coeff 3*T.coeff 8+T.coeff 4*T.coeff 7+T.coeff 5*T.coeff 6+T.coeff 6*T.coeff 5+T.coeff 7*T.coeff 4+T.coeff 8*T.coeff 3+T.coeff 9*T.coeff 2+T.coeff 10*T.coeff 1+T.coeff 11*T.coeff 0 :=
    Six.coeff_window ht.degree.le ht.degree.le 11 (by decide)
  have c12 : (T*T).coeff 12=0+T.coeff 0*T.coeff 12+T.coeff 1*T.coeff 11+T.coeff 2*T.coeff 10+T.coeff 3*T.coeff 9+T.coeff 4*T.coeff 8+T.coeff 5*T.coeff 7+T.coeff 6*T.coeff 6+T.coeff 7*T.coeff 5+T.coeff 8*T.coeff 4+T.coeff 9*T.coeff 3+T.coeff 10*T.coeff 2+T.coeff 11*T.coeff 1+T.coeff 12*T.coeff 0 :=
    Six.coeff_window ht.degree.le ht.degree.le 12 (by decide)
  have c13 : (T*T).coeff 13=0+T.coeff 1*T.coeff 12+T.coeff 2*T.coeff 11+T.coeff 3*T.coeff 10+T.coeff 4*T.coeff 9+T.coeff 5*T.coeff 8+T.coeff 6*T.coeff 7+T.coeff 7*T.coeff 6+T.coeff 8*T.coeff 5+T.coeff 9*T.coeff 4+T.coeff 10*T.coeff 3+T.coeff 11*T.coeff 2+T.coeff 12*T.coeff 1 :=
    Six.coeff_window ht.degree.le ht.degree.le 13 (by decide)
  have c14 : (T*T).coeff 14=0+T.coeff 2*T.coeff 12+T.coeff 3*T.coeff 11+T.coeff 4*T.coeff 10+T.coeff 5*T.coeff 9+T.coeff 6*T.coeff 8+T.coeff 7*T.coeff 7+T.coeff 8*T.coeff 6+T.coeff 9*T.coeff 5+T.coeff 10*T.coeff 4+T.coeff 11*T.coeff 3+T.coeff 12*T.coeff 2 :=
    Six.coeff_window ht.degree.le ht.degree.le 14 (by decide)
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
  have t1 : T.coeff 1=L.coeff 1+(0+V.coeff 0*W.coeff 1+V.coeff 1*W.coeff 0) := by
    rw [et,coeff_add]
    exact congrArg (L.coeff 1 + ·) (Six.coeff_window hv.degree.le hw.degree.le 1 (by decide))
  have t2 : T.coeff 2=L.coeff 2+(0+V.coeff 0*W.coeff 2+V.coeff 1*W.coeff 1+V.coeff 2*W.coeff 0) := by
    rw [et,coeff_add]
    exact congrArg (L.coeff 2 + ·) (Six.coeff_window hv.degree.le hw.degree.le 2 (by decide))
  have t3 : T.coeff 3=L.coeff 3+(0+V.coeff 0*W.coeff 3+V.coeff 1*W.coeff 2+V.coeff 2*W.coeff 1+V.coeff 3*W.coeff 0) := by
    rw [et,coeff_add]
    exact congrArg (L.coeff 3 + ·) (Six.coeff_window hv.degree.le hw.degree.le 3 (by decide))
  have t4 : T.coeff 4=L.coeff 4+(0+V.coeff 0*W.coeff 4+V.coeff 1*W.coeff 3+V.coeff 2*W.coeff 2+V.coeff 3*W.coeff 1+V.coeff 4*W.coeff 0) := by
    rw [et,coeff_add]
    exact congrArg (L.coeff 4 + ·) (Six.coeff_window hv.degree.le hw.degree.le 4 (by decide))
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
  unfold yChannel
  rw [y25,y23,y21,y19]
  simp only [c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,p10,p9,ht.top,
    show T.coeff 11=0 from ht.prev (by decide),hv.top,show V.coeff 7=0 from hv.prev (by decide),
    zero_mul,mul_zero,add_zero,zero_add,one_mul,mul_one]
  simp only [t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,hv.top,show V.coeff 7=0 from hv.prev (by decide),
    hw.top,show W.coeff 3=0 from hw.prev (by decide),
    coeff_eq_zero_above hl (by decide : 6<7),coeff_eq_zero_above hl (by decide : 6<8),
    coeff_eq_zero_above hl (by decide : 6<9),coeff_eq_zero_above hl (by decide : 6<10),
    zero_mul,mul_zero,add_zero,zero_add,one_mul,mul_one]
  constructor
  · unfold coefficientOne adjustedH vB vL vH
    ring
  unfold highRemainder highBase adjustedN adjustedH kCol lambdaCol n23 n25 nH nY nB nL
  ring

#print axioms upper_slots
end

end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
