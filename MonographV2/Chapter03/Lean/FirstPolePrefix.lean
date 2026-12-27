import SecondOriginalHConstant
import BRowInputGauge
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.LinearCombination

/-! High coefficients of the original degree-twelve factor. At this stage
there is no pole assumption and P₁₁ is arbitrary. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Polynomial OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

structure Six (R : Type) where
  a : R
  b : R
  d : R
  z : R
  f : R
  g : R

namespace Six
variable {R : Type} [CommRing R]

def top (P : R[X]) (n : ℕ) : Six R :=
  ⟨P.coeff (n-2),P.coeff (n-3),P.coeff (n-4),P.coeff (n-5),P.coeff (n-6),P.coeff (n-7)⟩

def atScale (x : Six R) (r : R) : Six R :=
  ⟨r^2*x.a,r^3*x.b,r^4*x.d,r^5*x.z,r^6*x.f,r^7*x.g⟩

def equations (Y T : Six R) (U V : R) : Prop :=
  let A := Y.a-2*T.a
  let B := Y.b-2*T.b
  let C := Y.d-2*A*T.a-T.a*T.a-2*T.d
  let G := T.a-A
  let H := T.b-B
  let I := T.d-A*G-C
  let D := T.z-A*H-B*G
  3*T.z = Y.z-2*A*T.b-2*B*T.a-2*T.a*T.b+A*H+B*G ∧
    U = 3*T.f + (A*T.a*T.a+2*A*T.d+2*B*T.b+2*C*T.a+2*T.a*T.d+T.b*T.b-Y.f-A*I-B*H-C*G) ∧
    V = 3*T.g + (2*A*T.a*T.b+B*T.a*T.a+2*A*T.z+2*B*T.d+2*C*T.b+2*D*T.a+
      2*T.a*T.z+2*T.b*T.d-Y.g-B*I-C*H-D*G)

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

theorem solve (a b d y w m n q p G V H U A B C D z E f F g I : R)
    (hy2 : -A-2*a+y=0)
    (hy3 : -B-2*b+w=0)
    (hy4 : -2*A*a-a*a-C-2*d+m=0)
    (hy5 : -2*A*b-2*B*a-2*a*b-D+n-2*z=0)
    (hy6 : -A*a*a-2*A*d-2*B*b-2*C*a-2*a*d-b*b-E-2*f+q=0)
    (hy7 : -2*A*a*b-B*a*a-2*A*z-2*B*d-2*C*b-2*D*a-2*a*z-2*b*d-F-2*g+p=0)
    (hl2 : -A-G+a=0)
    (hl3 : -B-H+b=0)
    (hl4 : -A*G-C-I+d=0)
    (hl5 : -A*H-B*G-D+z=0)
    (hl6 : -A*I-B*H-C*G-E-U+f=0)
    (hl7 : -B*I-C*H-D*G-F-V+g=0) :
    equations ⟨y,w,m,n,q,p⟩ ⟨a,b,d,z,f,g⟩ U V := by
  have eA : A=y-2*a := by linear_combination -hy2
  have eB : B=w-2*b := by linear_combination -hy3
  have eC : C=m-2*A*a-a*a-2*d := by linear_combination -hy4
  have eG : G=a-A := by linear_combination -hl2
  have eH : H=b-B := by linear_combination -hl3
  have eI : I=d-A*G-C := by linear_combination -hl4
  have eD : D=z-A*H-B*G := by linear_combination -hl5
  dsimp only [equations]
  rw [←eA,←eB,←eC,←eG,←eH,←eI,←eD]
  refine ⟨?_,?_,?_⟩
  · linear_combination hl5-hy5
  · linear_combination hy6-hl6
  · linear_combination hy7-hl7

variable [Nontrivial R]
theorem original {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hl : (lOf Y T).coeff 7=0) : equations (top Y 32) (top T 12)
      ((lOf Y T).coeff 6) ((lOf Y T).coeff 5) := by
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
  refine solve (T.coeff 10) (T.coeff 9) (T.coeff 8) (Y.coeff 30) (Y.coeff 29)
    (Y.coeff 28) (Y.coeff 27) (Y.coeff 26) (Y.coeff 25)
    (W.coeff 2) (L.coeff 5) (W.coeff 1) (L.coeff 6) (V.coeff 6) (V.coeff 5)
    (V.coeff 4) (V.coeff 3) (T.coeff 7) (V.coeff 2) (T.coeff 6) (V.coeff 1)
    (T.coeff 5) (W.coeff 0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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

theorem physical (x : AffineB.Labels R) : equations
    (top (AffineB.F x) 32) (top (AffineB.twelfth x) 12) ((origL x).coeff 6) ((origL x).coeff 5) :=
  original (AffineB.F_top x) (AffineB.twelfth_top x) (orig_corr (z:=x)).2.1

#print axioms solve
#print axioms original
#print axioms physical
end Six
end
end MultiplicationBudget.BReflection.GeometricMass
