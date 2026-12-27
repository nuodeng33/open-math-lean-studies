import SecondPoleLinkHighExpansion
import SecondPoleLinkLowPair

/-! Exact constant and both linear displacement coefficients of the
corrected mixed third slot. Only the first seven high coefficients
enter the argument. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

variable {R : Type} [CommRing R]

def tenA (V W : R[X]) := 2*W.coeff 2-V.coeff 6
def tenB (V W : R[X]) := 2*W.coeff 1-V.coeff 5

def tenTop (V W : R[X]) :=
  8*V.coeff 3-16*W.coeff 2*W.coeff 1+top29 V W*tenA V W+top30 V W*tenB V W

def tenR (V W : R[X]) :=
  8*V.coeff 2-top30 V W*V.coeff 4-top29 V W*V.coeff 5

def tenS (V W : R[X]) :=
  8*(V.coeff 1-V.coeff 6*V.coeff 3)-
    top30 V W*(V.coeff 3-V.coeff 6*V.coeff 5)-top29 V W*(V.coeff 4-(V.coeff 6)^2)

def tenX (A B C G H I : R) :=
  6*(2*G-A)*(I-C)+A^2*(55*A+120*G)+G^2*(81*A+14*G)-33*B^2-54*B*H-8*H^2

def tenY (A B C G H I n : R) :=
  6*(2*H-B)*(I-C)+A^2*(219*B+162*H)+A*G*(306*B+198*H)+G^2*(105*B+50*H)-(27*A+18*G)*n

theorem ten_arithmetic (a b d z f g A B C D E F G H I U V m n q p : R)
    (hy4 : -2*A*a-a*a-C-2*d+m=0)
    (hy5 : -2*A*b-2*B*a-2*a*b-D+n-2*z=0)
    (hy6 : -A*a*a-2*A*d-2*B*b-2*C*a-2*a*d-b*b-E-2*f+q=0)
    (hy7 : -2*A*a*b-B*a*a-2*A*z-2*B*d-2*C*b-2*D*a-2*a*z-2*b*d-F-2*g+p=0)
    (hl2 : -A-G+a=0)
    (hl3 : -B-H+b=0)
    (hl4 : -A*G-C-I+d=0)
    (hl5 : -A*H-B*G-D+z=0)
    (hl6 : -A*I-B*H-C*G-E-U+f=0)
    (hl7 : -B*I-C*H-D*G-F-V+g=0)
    : let y := 3*A+2*G
      let w := 3*B+2*H
      let α := 2*G-A
      let β := 2*H-B
      3*(8*D-16*G*H+w*α+y*β)=8*n-7*y*w-3*α*β ∧
      3*(8*E-y*C-w*B)+16*U-8*q+7*y*m=tenX A B C G H I ∧
      3*(3*(8*(F-A*D)-y*(D-A*B)-w*(C-A^2))+16*V-8*p+7*w*m)=3*tenY A B C G H I n := by
  dsimp only [tenX,tenY]
  refine ⟨?_,?_,?_⟩
  · linear_combination
      (-8)*hy5 +
      (-32*B-16*H)*hl2 +
      (-16*A-16*a)*hl3 +
      (-16)*hl5
  · linear_combination
      (21*A+14*G)*hy4 +
      (-8)*hy6 +
      (55*A*A+39*A*G+13*A*a+14*G*G+14*G*a-32*C-16*I)*hl2 +
      (-24*B-8*H-8*b)*hl3 +
      (26*A+28*G-16*a)*hl4 +
      (-16)*hl6
  · linear_combination
      (63*B+42*H)*hy4 +
      (49*A+22*G+32*a)*hy5 +
      (-24)*hy7 +
      (505*A*B+320*A*H+271*B*G+167*B*a+150*G*H+106*H*a-32*n)*hl2 +
      (98*A*A-4*A*G+114*A*a+44*G*a+64*a*a-96*C-48*I)*hl3 +
      (78*B+84*H-48*b)*hl4 +
      (50*A+44*G+16*a)*hl5 +
      (-48)*hl7

variable [Nontrivial R]

theorem ten_readout {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hl : (lOf Y T).coeff 7=0) :
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let y := top30 V W
    let w := top29 V W
    3*tenTop V W=8*Y.coeff 27-7*y*w-3*tenA V W*tenB V W ∧
    3*tenR V W+16*L.coeff 6-8*Y.coeff 26+7*y*Y.coeff 28=
      tenX (V.coeff 6) (V.coeff 5) (V.coeff 4) (W.coeff 2) (W.coeff 1) (W.coeff 0) ∧
    3*(3*tenS V W+16*L.coeff 5-8*Y.coeff 25+7*w*Y.coeff 28)=
      3*tenY (V.coeff 6) (V.coeff 5) (V.coeff 4) (W.coeff 2) (W.coeff 1) (W.coeff 0)
        (Y.coeff 27) := by
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  have hv : Centered V 8 := v_top hy ht
  have hw : Centered W 4 := w_top hy ht
  have hu : Centered (T*T) 24 := ht.mul ht
  have hL : L.natDegree ≤ 6 :=
    degree_drop_of_coeff (show L.natDegree ≤ 7 from Nat.le_of_lt_succ (l_bound hy ht)) hl (by decide)
  have hP : (pOf Y T).natDegree ≤ 11 := Nat.le_of_lt_succ (p_bound ht)
  have hR : (Y%ₘT).natDegree < 12 := rem_bound ht.monic ht.degree (by decide)
  have hTP : (T*pOf Y T).natDegree ≤ 23 := natDegree_mul_le.trans (by rw [ht.degree];omega)
  have hY (j : ℕ) (hj : 23<j) : Y.coeff j=(T*T*V).coeff j := by
    have h := congrArg (fun p : R[X] => p.coeff j) (v_decompose Y T)
    change (Y%ₘT+T*pOf Y T+T*T*V).coeff j=Y.coeff j at h
    rw [coeff_add,coeff_add,coeff_eq_zero_of_natDegree_lt (by omega : (Y%ₘT).natDegree<j),
      coeff_eq_zero_above hTP hj,zero_add,zero_add] at h
    exact h.symm
  have hT (j : ℕ) : T.coeff j=L.coeff j+(V*W).coeff j := by
    have h : L+V*W=T := modByMonic_add_div _ _
    exact (congrArg (fun p : R[X] => p.coeff j) h.symm).trans (coeff_add _ _ _)
  have b2 : (T*T).coeff 22=2*(T.coeff 10) := by
    rw [coeff_window ht.degree.le ht.degree.le 22 (by decide)]
    change 0+T.coeff 10*T.coeff 12+T.coeff 11*T.coeff 11+T.coeff 12*T.coeff 10=2*(T.coeff 10)
    rw [ht.top,ht.prev (by decide)]
    ring
  have b3 : (T*T).coeff 21=2*(T.coeff 9) := by
    rw [coeff_window ht.degree.le ht.degree.le 21 (by decide)]
    change 0+T.coeff 9*T.coeff 12+T.coeff 10*T.coeff 11+T.coeff 11*T.coeff 10+T.coeff 12*T.coeff 9=2*(T.coeff 9)
    rw [ht.top,ht.prev (by decide)]
    ring
  have b4 : (T*T).coeff 20=(T.coeff 10)*(T.coeff 10)+2*(T.coeff 8) := by
    rw [coeff_window ht.degree.le ht.degree.le 20 (by decide)]
    change 0+T.coeff 8*T.coeff 12+T.coeff 9*T.coeff 11+T.coeff 10*T.coeff 10+T.coeff 11*T.coeff 9+T.coeff 12*T.coeff 8=(T.coeff 10)*(T.coeff 10)+2*(T.coeff 8)
    rw [ht.top,ht.prev (by decide)]
    ring
  have b5 : (T*T).coeff 19=2*(T.coeff 10)*(T.coeff 9)+2*(T.coeff 7) := by
    rw [coeff_window ht.degree.le ht.degree.le 19 (by decide)]
    change 0+T.coeff 7*T.coeff 12+T.coeff 8*T.coeff 11+T.coeff 9*T.coeff 10+T.coeff 10*T.coeff 9+T.coeff 11*T.coeff 8+T.coeff 12*T.coeff 7=2*(T.coeff 10)*(T.coeff 9)+2*(T.coeff 7)
    rw [ht.top,ht.prev (by decide)]
    ring
  have b6 : (T*T).coeff 18=2*(T.coeff 10)*(T.coeff 8)+(T.coeff 9)*(T.coeff 9)+2*(T.coeff 6) := by
    rw [coeff_window ht.degree.le ht.degree.le 18 (by decide)]
    change 0+T.coeff 6*T.coeff 12+T.coeff 7*T.coeff 11+T.coeff 8*T.coeff 10+T.coeff 9*T.coeff 9+T.coeff 10*T.coeff 8+T.coeff 11*T.coeff 7+T.coeff 12*T.coeff 6=2*(T.coeff 10)*(T.coeff 8)+(T.coeff 9)*(T.coeff 9)+2*(T.coeff 6)
    rw [ht.top,ht.prev (by decide)]
    ring
  have b7 : (T*T).coeff 17=2*(T.coeff 10)*(T.coeff 7)+2*(T.coeff 9)*(T.coeff 8)+2*(T.coeff 5) := by
    rw [coeff_window ht.degree.le ht.degree.le 17 (by decide)]
    change 0+T.coeff 5*T.coeff 12+T.coeff 6*T.coeff 11+T.coeff 7*T.coeff 10+T.coeff 8*T.coeff 9+T.coeff 9*T.coeff 8+T.coeff 10*T.coeff 7+T.coeff 11*T.coeff 6+T.coeff 12*T.coeff 5=2*(T.coeff 10)*(T.coeff 7)+2*(T.coeff 9)*(T.coeff 8)+2*(T.coeff 5)
    rw [ht.top,ht.prev (by decide)]
    ring
  refine ten_arithmetic
    (T.coeff 10) (T.coeff 9) (T.coeff 8) (T.coeff 7) (T.coeff 6) (T.coeff 5) (V.coeff 6) (V.coeff 5) (V.coeff 4) (V.coeff 3) (V.coeff 2) (V.coeff 1) (W.coeff 2) (W.coeff 1) (W.coeff 0) (L.coeff 6) (L.coeff 5) (Y.coeff 28) (Y.coeff 27) (Y.coeff 26) (Y.coeff 25)
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ 
  · rw [hY 28 (by decide),coeff_window hu.degree.le hv.degree.le 28 (by decide)]
    change -2*(V.coeff 6)*(T.coeff 10)-(T.coeff 10)*(T.coeff 10)-(V.coeff 4)-2*(T.coeff 8)+(0+(T*T).coeff 20*V.coeff 8+(T*T).coeff 21*V.coeff 7+(T*T).coeff 22*V.coeff 6+(T*T).coeff 23*V.coeff 5+(T*T).coeff 24*V.coeff 4)=0
    rw [hu.top,hu.prev (by decide),hv.top,hv.prev (by decide),b2,b3,b4]
    ring
  · rw [hY 27 (by decide),coeff_window hu.degree.le hv.degree.le 27 (by decide)]
    change -2*(V.coeff 6)*(T.coeff 9)-2*(V.coeff 5)*(T.coeff 10)-2*(T.coeff 10)*(T.coeff 9)-(V.coeff 3)+(0+(T*T).coeff 19*V.coeff 8+(T*T).coeff 20*V.coeff 7+(T*T).coeff 21*V.coeff 6+(T*T).coeff 22*V.coeff 5+(T*T).coeff 23*V.coeff 4+(T*T).coeff 24*V.coeff 3)-2*(T.coeff 7)=0
    rw [hu.top,hu.prev (by decide),hv.top,hv.prev (by decide),b2,b3,b4,b5]
    ring
  · rw [hY 26 (by decide),coeff_window hu.degree.le hv.degree.le 26 (by decide)]
    change -(V.coeff 6)*(T.coeff 10)*(T.coeff 10)-2*(V.coeff 6)*(T.coeff 8)-2*(V.coeff 5)*(T.coeff 9)-2*(V.coeff 4)*(T.coeff 10)-2*(T.coeff 10)*(T.coeff 8)-(T.coeff 9)*(T.coeff 9)-(V.coeff 2)-2*(T.coeff 6)+(0+(T*T).coeff 18*V.coeff 8+(T*T).coeff 19*V.coeff 7+(T*T).coeff 20*V.coeff 6+(T*T).coeff 21*V.coeff 5+(T*T).coeff 22*V.coeff 4+(T*T).coeff 23*V.coeff 3+(T*T).coeff 24*V.coeff 2)=0
    rw [hu.top,hu.prev (by decide),hv.top,hv.prev (by decide),b2,b3,b4,b5,b6]
    ring
  · rw [hY 25 (by decide),coeff_window hu.degree.le hv.degree.le 25 (by decide)]
    change -2*(V.coeff 6)*(T.coeff 10)*(T.coeff 9)-(V.coeff 5)*(T.coeff 10)*(T.coeff 10)-2*(V.coeff 6)*(T.coeff 7)-2*(V.coeff 5)*(T.coeff 8)-2*(V.coeff 4)*(T.coeff 9)-2*(V.coeff 3)*(T.coeff 10)-2*(T.coeff 10)*(T.coeff 7)-2*(T.coeff 9)*(T.coeff 8)-(V.coeff 1)-2*(T.coeff 5)+(0+(T*T).coeff 17*V.coeff 8+(T*T).coeff 18*V.coeff 7+(T*T).coeff 19*V.coeff 6+(T*T).coeff 20*V.coeff 5+(T*T).coeff 21*V.coeff 4+(T*T).coeff 22*V.coeff 3+(T*T).coeff 23*V.coeff 2+(T*T).coeff 24*V.coeff 1)=0
    rw [hu.top,hu.prev (by decide),hv.top,hv.prev (by decide),b2,b3,b4,b5,b6,b7]
    ring
  · rw [hT 10,coeff_window hv.degree.le hw.degree.le 10 (by decide)]
    change -(V.coeff 6)-(W.coeff 2)+(L.coeff 10+(0+V.coeff 6*W.coeff 4+V.coeff 7*W.coeff 3+V.coeff 8*W.coeff 2))=0
    rw [coeff_eq_zero_above hL (by decide : 6<10),hv.top,hv.prev (by decide),hw.top,hw.prev (by decide)]
    ring
  · rw [hT 9,coeff_window hv.degree.le hw.degree.le 9 (by decide)]
    change -(V.coeff 5)-(W.coeff 1)+(L.coeff 9+(0+V.coeff 5*W.coeff 4+V.coeff 6*W.coeff 3+V.coeff 7*W.coeff 2+V.coeff 8*W.coeff 1))=0
    rw [coeff_eq_zero_above hL (by decide : 6<9),hv.top,hv.prev (by decide),hw.top,hw.prev (by decide)]
    ring
  · rw [hT 8,coeff_window hv.degree.le hw.degree.le 8 (by decide)]
    change -(V.coeff 6)*(W.coeff 2)-(V.coeff 4)-(W.coeff 0)+(L.coeff 8+(0+V.coeff 4*W.coeff 4+V.coeff 5*W.coeff 3+V.coeff 6*W.coeff 2+V.coeff 7*W.coeff 1+V.coeff 8*W.coeff 0))=0
    rw [coeff_eq_zero_above hL (by decide : 6<8),hv.top,hv.prev (by decide),hw.top,hw.prev (by decide)]
    ring
  · rw [hT 7,coeff_window hv.degree.le hw.degree.le 7 (by decide)]
    change -(V.coeff 6)*(W.coeff 1)-(V.coeff 5)*(W.coeff 2)-(V.coeff 3)+(L.coeff 7+(0+V.coeff 3*W.coeff 4+V.coeff 4*W.coeff 3+V.coeff 5*W.coeff 2+V.coeff 6*W.coeff 1+V.coeff 7*W.coeff 0))=0
    rw [coeff_eq_zero_above hL (by decide : 6<7),hv.prev (by decide),hw.top,hw.prev (by decide)]
    ring
  · rw [hT 6,coeff_window hv.degree.le hw.degree.le 6 (by decide)]
    change -(V.coeff 6)*(W.coeff 0)-(V.coeff 5)*(W.coeff 1)-(V.coeff 4)*(W.coeff 2)-(V.coeff 2)-(L.coeff 6)+(L.coeff 6+(0+V.coeff 2*W.coeff 4+V.coeff 3*W.coeff 3+V.coeff 4*W.coeff 2+V.coeff 5*W.coeff 1+V.coeff 6*W.coeff 0))=0
    rw [hw.top,hw.prev (by decide)]
    ring
  · rw [hT 5,coeff_window hv.degree.le hw.degree.le 5 (by decide)]
    change -(V.coeff 5)*(W.coeff 0)-(V.coeff 4)*(W.coeff 1)-(V.coeff 3)*(W.coeff 2)-(V.coeff 1)-(L.coeff 5)+(L.coeff 5+(0+V.coeff 1*W.coeff 4+V.coeff 2*W.coeff 3+V.coeff 3*W.coeff 2+V.coeff 4*W.coeff 1+V.coeff 5*W.coeff 0))=0
    rw [hw.top,hw.prev (by decide)]
    ring

#print axioms tenA
#print axioms tenB
#print axioms tenTop
#print axioms tenR
#print axioms tenS
#print axioms tenX
#print axioms tenY
#print axioms ten_arithmetic
#print axioms ten_readout
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
