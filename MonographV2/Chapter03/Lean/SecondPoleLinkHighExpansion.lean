import SecondOriginalHConstant
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.DualNumber

/-! Explicit coefficient of the genuine undisplaced high row. The proof
uses coefficient windows for the monic divisions and an integer linear
combination of the displayed coefficients. -/

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000

variable {R : Type} [CommRing R]

def divWindow (p q : R[X]) (k i : ℕ) : ℕ → R
  | 0 => 0
  | n+1 => divWindow p q k i n+p.coeff (i+n)*q.coeff (k-(i+n))

theorem divWindow_eq (p q : R[X]) (k i : ℕ) (n : ℕ) :
    divWindow p q k i n =
      ∑ j ∈ Finset.range n, p.coeff (i+j)*q.coeff (k-(i+j)) := by
  induction n with
  | zero => rw [divWindow,Finset.range_zero,Finset.sum_empty]
  | succ n ih => rw [divWindow,ih,Finset.sum_range_succ]

theorem coeff_window {p q : R[X]} {m n : ℕ} (hp : p.natDegree ≤ m)
    (hq : q.natDegree ≤ n) (k : ℕ) (hk : k ≤ m+n) :
    (p*q).coeff k = divWindow p q k (k-n) (min m k+1-(k-n)) := by
  let f (i : ℕ) := p.coeff i*q.coeff (k-i)
  have h₁ : (p*q).coeff k = ∑ j ∈ Finset.range (k+1), f j := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h₂ : ∑ j ∈ Finset.range (min m k+1), f j = ∑ j ∈ Finset.range (k+1), f j := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j hj hh
    rw [Finset.mem_range] at hj hh
    unfold f
    rw [coeff_eq_zero_above hp (by omega : m<j),zero_mul]
  have h₃ : ∑ j ∈ Finset.range (k-n), f j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    unfold f
    rw [coeff_eq_zero_above hq (by omega : n<k-j),mul_zero]
  rw [h₁,←h₂,divWindow_eq]
  have h := Finset.sum_range_add f (k-n) (min m k+1-(k-n))
  rw [h₃,zero_add,show k-n+(min m k+1-(k-n))=min m k+1 by omega] at h
  exact h

-- Arithmetic for the slope
def twiceSlope (a b d y w m n q p J : R) : R :=
  200*a*a*a*b-70*a*a*a*w-150*a*a*b*y+48*a*a*w*y+2*a*w*y*y+10*b*y*y*y-4*w*y*y*y+3*a*a*n-240*a*b*d+90*a*b*m+90*a*d*w-32*a*m*w-40*b*b*b+45*b*b*w+90*b*d*y-32*b*m*y-16*b*w*w-32*d*w*y+12*m*w*y+2*w*w*w-2*a*p-2*b*q-2*d*n+J

theorem slope_arithmetic (a b d y w m n q p J L G V H U A B C D z E f F g t I : R)
    (hy2 : -A-2*a+y=0)
    (hy3 : -B-2*b+w=0)
    (hy4 : -2*A*a-a*a-C-2*d+m=0)
    (hy5 : -2*A*b-2*B*a-2*a*b-D+n-2*z=0)
    (hy6 : -A*a*a-2*A*d-2*B*b-2*C*a-2*a*d-b*b-E-2*f+q=0)
    (hy7 : -2*A*a*b-B*a*a-2*A*z-2*B*d-2*C*b-2*D*a-2*a*z-2*b*d-F-2*g+p=0)
    (hy9 : -2*A*a*z-2*A*b*d-2*B*a*d-B*b*b-2*C*a*b-D*a*a-2*A*g-2*B*f-2*C*z-2*D*d-2*E*b-2*F*a-2*a*g-2*b*f-2*d*z+J-2*t=0)
    (hl2 : -A-G+a=0)
    (hl3 : -B-H+b=0)
    (hl4 : -A*G-C-I+d=0)
    (hl5 : -A*H-B*G-D+z=0)
    (hl6 : -A*I-B*H-C*G-E-U+f=0)
    (hl7 : -B*I-C*H-D*G-F-V+g=0)
    (hl9 : -D*I-E*H-F*G-L+t=0)
    : 6*(L-G*V-H*U) = 3*twiceSlope a b d y w m n q p J := by
  unfold twiceSlope
  linear_combination
    (-30*A*A*b+12*A*A*w-120*A*a*b+42*A*a*w-30*A*b*y+12*A*w*y+330*a*a*b-108*a*a*w-60*a*b*y+18*a*w*y-30*b*y*y+12*w*y*y-270*b*d+96*b*m+96*d*w-36*m*w)*hy2 +
    (12*A*A*A+66*A*A*a-24*A*a*a-6*a*a*a+96*A*d-36*A*m-6*B*B+24*B*b-6*B*w-78*a*d+24*a*m-63*b*b+36*b*w-6*w*w)*hy3 +
    (-36*A*B+24*A*b+24*B*a-30*a*b)*hy4 +
    (-2*A*G-2*A*a-2*G*G-7*a*a+6*d)*hy5 +
    (6*b)*hy6 +
    (6*a)*hy7 +
    (-3)*hy9 +
    (-12*A*A*B+6*A*A*b+2*A*B*G-4*A*B*a+8*A*G*b+8*A*a*b+4*B*G*G+8*B*G*a+10*B*a*a+4*G*a*b+4*a*a*b+24*B*C-12*B*d-12*C*b-2*G*n-2*a*n+6*g)*hl2 +
    (10*A*A*G-2*A*A*a+4*A*G*G+2*A*a*a+12*A*C-12*A*d+6*B*B-6*B*H-6*B*b-12*C*G+6*f)*hl3 +
    (-6*A*H-6*B*G+6*D)*hl4 +
    (-4*A*G+2*A*a-4*G*G-2*a*a-6*C+6*d)*hl5 +
    (6*H)*hl6 +
    (6*G)*hl7 +
    (-6)*hl9

variable [Nontrivial R]

theorem slope_readout {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hl : (lOf Y T).coeff 7=0) (hp : (pOf Y T).coeff 11=0) :
    let W := wOf Y T
    let L := lOf Y T
    6*(L.coeff 3-W.coeff 2*L.coeff 5-W.coeff 1*L.coeff 6) =
      3*twiceSlope (T.coeff 10) (T.coeff 9) (T.coeff 8) (Y.coeff 30) (Y.coeff 29)
        (Y.coeff 28) (Y.coeff 27) (Y.coeff 26) (Y.coeff 25) (Y.coeff 23) := by
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  have hv : Centered V 8 := v_top hy ht
  have hw : Centered W 4 := w_top hy ht
  have hu : Centered (T*T) 24 := ht.mul ht
  have hL : L.natDegree ≤ 6 :=
    degree_drop_of_coeff (show L.natDegree ≤ 7 from Nat.le_of_lt_succ (l_bound hy ht)) hl (by decide)
  have hP : (pOf Y T).natDegree ≤ 10 :=
    degree_drop_of_coeff (show (pOf Y T).natDegree ≤ 11 from Nat.le_of_lt_succ (p_bound ht)) hp (by decide)
  have hR : (Y%ₘT).natDegree < 12 := rem_bound ht.monic ht.degree (by decide)
  have hTP : (T*pOf Y T).natDegree ≤ 22 := natDegree_mul_le.trans (by rw [ht.degree];omega)
  have hY (j : ℕ) (hj : 22<j) : Y.coeff j=(T*T*V).coeff j := by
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
  have b8 : (T*T).coeff 16=2*(T.coeff 10)*(T.coeff 6)+2*(T.coeff 9)*(T.coeff 7)+(T.coeff 8)*(T.coeff 8)+2*(T.coeff 4) := by
    rw [coeff_window ht.degree.le ht.degree.le 16 (by decide)]
    change 0+T.coeff 4*T.coeff 12+T.coeff 5*T.coeff 11+T.coeff 6*T.coeff 10+T.coeff 7*T.coeff 9+T.coeff 8*T.coeff 8+T.coeff 9*T.coeff 7+T.coeff 10*T.coeff 6+T.coeff 11*T.coeff 5+T.coeff 12*T.coeff 4=2*(T.coeff 10)*(T.coeff 6)+2*(T.coeff 9)*(T.coeff 7)+(T.coeff 8)*(T.coeff 8)+2*(T.coeff 4)
    rw [ht.top,ht.prev (by decide)]
    ring
  have b9 : (T*T).coeff 15=2*(T.coeff 10)*(T.coeff 5)+2*(T.coeff 9)*(T.coeff 6)+2*(T.coeff 8)*(T.coeff 7)+2*(T.coeff 3) := by
    rw [coeff_window ht.degree.le ht.degree.le 15 (by decide)]
    change 0+T.coeff 3*T.coeff 12+T.coeff 4*T.coeff 11+T.coeff 5*T.coeff 10+T.coeff 6*T.coeff 9+T.coeff 7*T.coeff 8+T.coeff 8*T.coeff 7+T.coeff 9*T.coeff 6+T.coeff 10*T.coeff 5+T.coeff 11*T.coeff 4+T.coeff 12*T.coeff 3=2*(T.coeff 10)*(T.coeff 5)+2*(T.coeff 9)*(T.coeff 6)+2*(T.coeff 8)*(T.coeff 7)+2*(T.coeff 3)
    rw [ht.top,ht.prev (by decide)]
    ring
  refine slope_arithmetic
    (T.coeff 10) (T.coeff 9) (T.coeff 8) (Y.coeff 30) (Y.coeff 29) (Y.coeff 28) (Y.coeff 27) (Y.coeff 26) (Y.coeff 25) (Y.coeff 23) (L.coeff 3) (W.coeff 2) (L.coeff 5) (W.coeff 1) (L.coeff 6) (V.coeff 6) (V.coeff 5) (V.coeff 4) (V.coeff 3) (T.coeff 7) (V.coeff 2) (T.coeff 6) (V.coeff 1) (T.coeff 5) (T.coeff 3) (W.coeff 0)
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ 
  · rw [hY 30 (by decide),coeff_window hu.degree.le hv.degree.le 30 (by decide)]
    change -(V.coeff 6)-2*(T.coeff 10)+(0+(T*T).coeff 22*V.coeff 8+(T*T).coeff 23*V.coeff 7+(T*T).coeff 24*V.coeff 6)=0
    rw [hu.top,hu.prev (by decide),hv.top,hv.prev (by decide),b2]
    ring
  · rw [hY 29 (by decide),coeff_window hu.degree.le hv.degree.le 29 (by decide)]
    change -(V.coeff 5)-2*(T.coeff 9)+(0+(T*T).coeff 21*V.coeff 8+(T*T).coeff 22*V.coeff 7+(T*T).coeff 23*V.coeff 6+(T*T).coeff 24*V.coeff 5)=0
    rw [hu.top,hu.prev (by decide),hv.top,hv.prev (by decide),b2,b3]
    ring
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
  · rw [hY 23 (by decide),coeff_window hu.degree.le hv.degree.le 23 (by decide)]
    change -2*(V.coeff 6)*(T.coeff 10)*(T.coeff 7)-2*(V.coeff 6)*(T.coeff 9)*(T.coeff 8)-2*(V.coeff 5)*(T.coeff 10)*(T.coeff 8)-(V.coeff 5)*(T.coeff 9)*(T.coeff 9)-2*(V.coeff 4)*(T.coeff 10)*(T.coeff 9)-(V.coeff 3)*(T.coeff 10)*(T.coeff 10)-2*(V.coeff 6)*(T.coeff 5)-2*(V.coeff 5)*(T.coeff 6)-2*(V.coeff 4)*(T.coeff 7)-2*(V.coeff 3)*(T.coeff 8)-2*(V.coeff 2)*(T.coeff 9)-2*(V.coeff 1)*(T.coeff 10)-2*(T.coeff 10)*(T.coeff 5)-2*(T.coeff 9)*(T.coeff 6)-2*(T.coeff 8)*(T.coeff 7)+(0+(T*T).coeff 15*V.coeff 8+(T*T).coeff 16*V.coeff 7+(T*T).coeff 17*V.coeff 6+(T*T).coeff 18*V.coeff 5+(T*T).coeff 19*V.coeff 4+(T*T).coeff 20*V.coeff 3+(T*T).coeff 21*V.coeff 2+(T*T).coeff 22*V.coeff 1+(T*T).coeff 23*V.coeff 0)-2*(T.coeff 3)=0
    rw [hu.prev (by decide),hv.top,hv.prev (by decide),b2,b3,b4,b5,b6,b7,b8,b9]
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
  · rw [hT 3,coeff_window hv.degree.le hw.degree.le 3 (by decide)]
    change -(V.coeff 3)*(W.coeff 0)-(V.coeff 2)*(W.coeff 1)-(V.coeff 1)*(W.coeff 2)-(L.coeff 3)+(L.coeff 3+(0+V.coeff 0*W.coeff 3+V.coeff 1*W.coeff 2+V.coeff 2*W.coeff 1+V.coeff 3*W.coeff 0))=0
    rw [hw.prev (by decide)]
    ring

#print axioms divWindow
#print axioms coeff_window
#print axioms twiceSlope
#print axioms slope_arithmetic
#print axioms slope_readout
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] [CharZero K]

def twiceOdd (a b d y w m n q p J : K) : K :=
  200*a^3*b-70*a^3*w-150*a^2*b*y+48*a^2*w*y+2*a*w*y^2+
  10*b*y^3-4*w*y^3+3*a^2*n-240*a*b*d+90*a*b*m+90*a*d*w-
  32*a*m*w+90*b*d*y-32*b*m*y-32*d*w*y+12*m*w*y-2*a*p-2*b*q-2*d*n+J

omit [CharZero K] in
theorem odd_slope (a b d y w m n q p J : K) :
    TrivSqZeroExt.snd (twiceSlope (R:=DualNumber K) ⟨a,0⟩ ⟨0,b⟩ ⟨d,0⟩ ⟨y,0⟩ ⟨0,w⟩
      ⟨m,0⟩ ⟨0,n⟩ ⟨q,0⟩ ⟨0,p⟩ ⟨0,J⟩)=twiceOdd a b d y w m n q p J := by
  unfold twiceSlope
  change ((((((((((((((((((((((((((((200:K)*a)*a)*a)*b+((((200:K)*a)*a)*(0:K)+(((200:K)*a)*(0:K)+((200:K)*(0:K)+(0:K)*a)*a)*a)*(0:K))-(((((70:K)*a)*a)*a)*w+((((70:K)*a)*a)*(0:K)+(((70:K)*a)*(0:K)+((70:K)*(0:K)+(0:K)*a)*a)*a)*(0:K)))-(((((150:K)*a)*a)*(0:K))*(0:K)+((((150:K)*a)*a)*b+(((150:K)*a)*(0:K)+((150:K)*(0:K)+(0:K)*a)*a)*(0:K))*y))+(((((48:K)*a)*a)*(0:K))*(0:K)+((((48:K)*a)*a)*w+(((48:K)*a)*(0:K)+((48:K)*(0:K)+(0:K)*a)*a)*(0:K))*y))+(((((2:K)*a)*(0:K))*y)*(0:K)+((((2:K)*a)*(0:K))*(0:K)+(((2:K)*a)*w+((2:K)*(0:K)+(0:K)*a)*(0:K))*y)*y))+(((((10:K)*(0:K))*y)*y)*(0:K)+((((10:K)*(0:K))*y)*(0:K)+(((10:K)*(0:K))*(0:K)+((10:K)*b+(0:K)*(0:K))*y)*y)*y))-(((((4:K)*(0:K))*y)*y)*(0:K)+((((4:K)*(0:K))*y)*(0:K)+(((4:K)*(0:K))*(0:K)+((4:K)*w+(0:K)*(0:K))*y)*y)*y))+((((3:K)*a)*a)*n+(((3:K)*a)*(0:K)+((3:K)*(0:K)+(0:K)*a)*a)*(0:K)))-((((240:K)*a)*(0:K))*(0:K)+(((240:K)*a)*b+((240:K)*(0:K)+(0:K)*a)*(0:K))*d))+((((90:K)*a)*(0:K))*(0:K)+(((90:K)*a)*b+((90:K)*(0:K)+(0:K)*a)*(0:K))*m))+((((90:K)*a)*d)*w+(((90:K)*a)*(0:K)+((90:K)*(0:K)+(0:K)*a)*d)*(0:K)))-((((32:K)*a)*m)*w+(((32:K)*a)*(0:K)+((32:K)*(0:K)+(0:K)*a)*m)*(0:K)))-((((40:K)*(0:K))*(0:K))*b+(((40:K)*(0:K))*b+((40:K)*b+(0:K)*(0:K))*(0:K))*(0:K)))+((((45:K)*(0:K))*(0:K))*w+(((45:K)*(0:K))*b+((45:K)*b+(0:K)*(0:K))*(0:K))*(0:K)))+((((90:K)*(0:K))*d)*(0:K)+(((90:K)*(0:K))*(0:K)+((90:K)*b+(0:K)*(0:K))*d)*y))-((((32:K)*(0:K))*m)*(0:K)+(((32:K)*(0:K))*(0:K)+((32:K)*b+(0:K)*(0:K))*m)*y))-((((16:K)*(0:K))*(0:K))*w+(((16:K)*(0:K))*w+((16:K)*b+(0:K)*(0:K))*(0:K))*(0:K)))-((((32:K)*d)*(0:K))*(0:K)+(((32:K)*d)*w+((32:K)*(0:K)+(0:K)*d)*(0:K))*y))+((((12:K)*m)*(0:K))*(0:K)+(((12:K)*m)*w+((12:K)*(0:K)+(0:K)*m)*(0:K))*y))+((((2:K)*(0:K))*(0:K))*w+(((2:K)*(0:K))*w+((2:K)*w+(0:K)*(0:K))*(0:K))*(0:K)))-(((2:K)*a)*p+((2:K)*(0:K)+(0:K)*a)*(0:K)))-(((2:K)*(0:K))*(0:K)+((2:K)*b+(0:K)*(0:K))*q))-(((2:K)*d)*n+((2:K)*(0:K)+(0:K)*d)*(0:K)))+J)=twiceOdd a b d y w m n q p J
  unfold twiceOdd
  ring

def slopeMain {T : Type} [CommRing T] (a d y m z : T) : T :=
  12800*a^2+4800*a*z*y-15360*d+5760*m-1800*z^2*y^2

def slopeRest {T : Type} [CommRing T] (a d y w m n q p J z : T) : T :=
  64*J+192*a^2*n+144*a*z*n*y-7*a*z*w*y^2-128*d*n+
    42*m*w*y+27*z^2*n*y^2-48*p*y-48*w*q

theorem split_twice (a b d y w m n q p J z : K) :
    256*twiceOdd (a+3*z*y/8) (b+3*w/8) d (z*y) w m (z*(n+7*y*w/8)) (z*q) p (z*J)
      +512*a*(p-7*w*m/8)+512*b*z*(q-7*y*m/8) =
    4*a*b*slopeMain a d y m z + z*(4*slopeRest a d y w m n q p J z-7*w*y^3*z^2)
      +1280*a^3*w-140*b*z^3*y^3 := by
  unfold twiceOdd slopeMain slopeRest
  ring

#print axioms twiceOdd
#print axioms odd_slope
#print axioms slopeMain
#print axioms slopeRest
#print axioms split_twice
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
