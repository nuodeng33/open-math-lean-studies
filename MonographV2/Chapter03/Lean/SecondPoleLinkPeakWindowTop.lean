import SecondPoleLinkPeakExtraRelations
import SecondPoleLinkHighExpansion
import SecondActualDualGrade
import SecondFiniteGradedHigh

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Window
open Polynomial OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
variable {K : Type} [Field K]

def pick (n : ℕ) : DualNumber K →+ K where
  toFun x := if n%2=0 then x.fst else x.snd
  map_zero' := by split <;> rfl
  map_add' := by intro x y;split <;> rfl

def read (P : (DualNumber K)[X]) (n : ℕ) := pick n (P.coeff n)

def span (a b : ℕ→K) (k i : ℕ) : ℕ→K
  | 0 => 0
  | n+1 => span a b k i n+if (i+n)%2=1 ∧ (k-(i+n))%2=1 then 0 else a (i+n)*b (k-(i+n))

def convolution (a b : ℕ→K) (m n k : ℕ) := span a b k (k-n) (min m k+1-(k-n))

variable {S : K≃+*K}

theorem parity {P : (DualNumber K)[X]} (hp : (secondDualGrade S).Good P) (k : ℕ) :
    if k%2=0 then (P.coeff k).snd=0 else (P.coeff k).fst=0 := by
  have h : secondDualPure S k (P.coeff k) := hp k
  rcases (show k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with e|e|e|e
  · rw [ite_eq_left (by omega)]
    simp only [secondDualPure,e] at h
    exact h.1
  · rw [ite_eq_right (by omega)]
    simp only [secondDualPure,e] at h
    exact h.1
  · rw [ite_eq_left (by omega)]
    simp only [secondDualPure,e] at h
    exact h.1
  rw [ite_eq_right (by omega)]
  simp only [secondDualPure,e] at h
  exact h.1

theorem mixed {P Q : (DualNumber K)[X]}
    (hp : (secondDualGrade S).Good P) (hq : (secondDualGrade S).Good Q) (i j : ℕ) :
    pick (i+j) (P.coeff i*Q.coeff j)=
      if i%2=1 ∧ j%2=1 then 0 else read P i*read Q j := by
  have a := parity hp i
  have b := parity hq j
  change (if (i+j)%2=0 then (P.coeff i).fst*(Q.coeff j).fst
    else (P.coeff i).fst*(Q.coeff j).snd+(P.coeff i).snd*(Q.coeff j).fst)=
      if i%2=1 ∧ j%2=1 then 0 else
        (if i%2=0 then (P.coeff i).fst else (P.coeff i).snd)*
        (if j%2=0 then (Q.coeff j).fst else (Q.coeff j).snd)
  split_ifs at * <;> first | omega | simp [*]

theorem select {P Q : (DualNumber K)[X]}
    (hp : (secondDualGrade S).Good P) (hq : (secondDualGrade S).Good Q) (k i n : ℕ)
    (h : i+n≤k+1) :
    pick k (divWindow P Q k i n)=span (read P) (read Q) k i n := by
  induction n with
  | zero => rw [divWindow,map_zero,span]
  | succ n ih =>
    rw [divWindow,map_add,ih (by omega),span]
    have e := mixed hp hq (i+n) (k-(i+n))
    rw [Nat.add_sub_of_le (by omega : i+n≤k)] at e
    rw [e]

theorem product {P Q : (DualNumber K)[X]}
    (hp : (secondDualGrade S).Good P) (hq : (secondDualGrade S).Good Q)
    {m n : ℕ} (hm : P.natDegree≤m) (hn : Q.natDegree≤n) (k : ℕ) (hk : k≤m+n) :
    read (P*Q) k=convolution (read P) (read Q) m n k := by
  rw [read,coeff_window hm hn k hk]
  exact select hp hq k _ _ (by omega)

structure Top (Y T V W B : ℕ→K) (p : K) : Prop where
  t12 : T 12=1
  t11 : T 11=0
  t4 : T 4=0
  t0 : T 0=0
  v8 : V 8=1
  v7 : V 7=0
  w4 : W 4=1
  w3 : W 3=0
  square : ∀ k, k≤24 → B k=convolution T T 12 12 k
  low : ∀ k, 5≤k → k≤10 → T k=convolution V W 8 4 k
  upper : ∀ k, 21≤k → k≤30 → Y k=convolution B V 24 8 k
  last : Y 19=p+convolution B V 24 8 19

theorem capture {Y T : (DualNumber K)[X]} (hy : Centered (R:=DualNumber K) Y 32) (ht : Centered (R:=DualNumber K) T 12)
    (hY : (secondDualGrade S).Good Y) (hT : (secondDualGrade S).Good T)
    (ht4 : T.coeff 4=0) (ht0 : T.coeff 0=0)
    (hL : (lOf Y T).natDegree≤4) (hP : (pOf Y T).natDegree≤8) :
    Top (read Y) (read T) (read (vOf Y T)) (read (wOf Y T)) (read (T*T))
      ((pOf Y T).coeff 7).snd := by
  let V := vOf Y T
  let W := wOf Y T
  let P := pOf Y T
  let L := lOf Y T
  let g := secondDualGrade S
  have hv : Centered V 8 := v_top hy ht
  have hw : Centered W 4 := w_top hy ht
  have hb : Centered (T*T) 24 := ht.mul ht
  have hv' := finite_high_graded_div g hy ht hY hT
  have hB := g.good_mul hT hT
  have hr : (Y%ₘT).natDegree<12 := rem_bound ht.monic ht.degree (by decide)
  have hp : (T*P).natDegree≤20 := natDegree_mul_le.trans (by rw [ht.degree];unfold P;omega)
  have total (k : ℕ) (hk : 12≤k) :
      Y.coeff k=(T*P).coeff k+(T*T*V).coeff k := by
    have e := congrArg (fun p : (DualNumber K)[X]=>p.coeff k) (v_decompose Y T)
    change (Y%ₘT+T*P+T*T*V).coeff k=Y.coeff k at e
    rw [coeff_add,coeff_add,coeff_eq_zero_of_natDegree_lt (hr.trans_le hk),zero_add] at e
    exact e.symm
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [read,ht.top];rfl
  · rw [read,show T.coeff 11=0 from ht.prev (by decide),map_zero]
  · rw [read,ht4,map_zero]
  · rw [read,ht0,map_zero]
  · rw [read,hv.top];rfl
  · rw [read,show V.coeff 7=0 from hv.prev (by decide),map_zero]
  · rw [read,hw.top];rfl
  · rw [read,show W.coeff 3=0 from hw.prev (by decide),map_zero]
  · exact fun k hk=>product hT hT ht.degree.le ht.degree.le k hk
  · intro k lo up
    have e : L+V*W=T := modByMonic_add_div _ _
    have e' := congrArg (fun p : (DualNumber K)[X]=>p.coeff k) e.symm
    change T.coeff k=(L+V*W).coeff k at e'
    rw [coeff_add,show L.coeff k=0 from coeff_eq_zero_above hL lo,zero_add] at e'
    rw [←product hv'.1 hv'.2.2.1 hv.degree.le hw.degree.le k (by omega),read,e']
    rfl
  · intro k lo up
    have e := total k (by omega)
    rw [coeff_eq_zero_above hp lo,zero_add] at e
    rw [←product hB hv'.1 hb.degree.le hv.degree.le k (by omega),read,e]
    rfl
  have z : (T*P).coeff 19=P.coeff 7 := by
    rw [coeff_window ht.degree.le hP 19 (by decide)]
    change 0+T.coeff 11*P.coeff 8+T.coeff 12*P.coeff 7=P.coeff 7
    rw [show T.coeff 11=0 from ht.prev (by decide),ht.top,zero_mul,zero_add,one_mul,zero_add]
  rw [←product hB hv'.1 hb.degree.le hv.degree.le 19 (by decide),
    read,total 19 (by decide),z,map_add]
  rfl

#print axioms pick
#print axioms read
#print axioms span
#print axioms convolution
#print axioms parity
#print axioms mixed
#print axioms select
#print axioms product
#print axioms Top
#print axioms capture
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Window

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Window
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 17000
variable {K : Type} [Field K]
theorem Top.relations {Y T V W B : ℕ→K} {p : K} (h : Top Y T V W B p) :
    Relations Y T V W p := by
  have b0 : B 24=1 := by
    have u := h.square 24 (by decide)
    change B 24=0+T 12*T 12 at u
    rw [h.t12] at u
    linear_combination u
  have b1 : B 23=0 := by
    have u := h.square 23 (by decide)
    change B 23=0+T 11*T 12+T 12*T 11 at u
    rw [h.t11,h.t12] at u
    linear_combination u
  have b2 : B 22=2*T 10 := by
    have u := h.square 22 (by decide)
    change B 22=0+T 10*T 12+0+T 12*T 10 at u
    rw [h.t12] at u
    linear_combination u
  have b3 : B 21=2*T 9 := by
    have u := h.square 21 (by decide)
    change B 21=0+T 9*T 12+T 10*T 11+T 11*T 10+T 12*T 9 at u
    rw [h.t12,h.t11] at u
    linear_combination u
  have b4 : B 20=T 10^2+2*T 8 := by
    have u := h.square 20 (by decide)
    change B 20=0+T 8*T 12+0+T 10*T 10+0+T 12*T 8 at u
    rw [h.t12] at u
    linear_combination u
  have b5 : B 19=2*T 10*T 9+2*T 7 := by
    have u := h.square 19 (by decide)
    change B 19=0+T 7*T 12+T 8*T 11+T 9*T 10+T 10*T 9+T 11*T 8+T 12*T 7 at u
    rw [h.t12,h.t11] at u
    linear_combination u
  have b6 : B 18=2*T 10*T 8+2*T 6 := by
    have u := h.square 18 (by decide)
    change B 18=0+T 6*T 12+0+T 8*T 10+0+T 10*T 8+0+T 12*T 6 at u
    rw [h.t12] at u
    linear_combination u
  have b7 : B 17=2*T 10*T 7+2*T 9*T 8+2*T 5 := by
    have u := h.square 17 (by decide)
    change B 17=0+T 5*T 12+T 6*T 11+T 7*T 10+T 8*T 9+T 9*T 8+T 10*T 7+T 11*T 6+T 12*T 5 at u
    rw [h.t12,h.t11] at u
    linear_combination u
  have b8 : B 16=2*T 10*T 6+T 8^2 := by
    have u := h.square 16 (by decide)
    change B 16=0+T 4*T 12+0+T 6*T 10+0+T 8*T 8+0+T 10*T 6+0+T 12*T 4 at u
    rw [h.t4,h.t12] at u
    linear_combination u
  have b9 : B 15=2*T 10*T 5+2*T 9*T 6+2*T 8*T 7+2*T 3 := by
    have u := h.square 15 (by decide)
    change B 15=0+T 3*T 12+T 4*T 11+T 5*T 10+T 6*T 9+T 7*T 8+T 8*T 7+T 9*T 6+T 10*T 5+T 11*T 4+T 12*T 3 at u
    rw [h.t12,h.t4,h.t11] at u
    linear_combination u
  have b10 : B 14=2*T 2+2*T 8*T 6 := by
    have u := h.square 14 (by decide)
    change B 14=0+T 2*T 12+0+T 4*T 10+0+T 6*T 8+0+T 8*T 6+0+T 10*T 4+0+T 12*T 2 at u
    rw [h.t12,h.t4] at u
    linear_combination u
  have b11 : B 13=2*T 1+2*T 10*T 3+2*T 8*T 5+2*T 7*T 6 := by
    have u := h.square 13 (by decide)
    change B 13=0+T 1*T 12+T 2*T 11+T 3*T 10+T 4*T 9+T 5*T 8+T 6*T 7+T 7*T 6+T 8*T 5+T 9*T 4+T 10*T 3+T 11*T 2+T 12*T 1 at u
    rw [h.t12,h.t11,h.t4] at u
    linear_combination u
  have b12 : B 12=2*T 2*T 10+T 6^2 := by
    have u := h.square 12 (by decide)
    change B 12=0+T 0*T 12+0+T 2*T 10+0+T 4*T 8+0+T 6*T 6+0+T 8*T 4+0+T 10*T 2+0+T 12*T 0 at u
    rw [h.t0,h.t12,h.t4] at u
    linear_combination u
  have b13 : B 11=2*T 2*T 9+2*T 1*T 10+2*T 8*T 3+2*T 6*T 5 := by
    have u := h.square 11 (by decide)
    change B 11=0+T 0*T 11+T 1*T 10+T 2*T 9+T 3*T 8+T 4*T 7+T 5*T 6+T 6*T 5+T 7*T 4+T 8*T 3+T 9*T 2+T 10*T 1+T 11*T 0 at u
    rw [h.t0,h.t11,h.t4] at u
    linear_combination u
  constructor
  · have u := h.upper 30 (by decide) (by decide)
    change Y 30=0+B 22*V 8+0+B 24*V 6 at u
    rw [b2,h.v8,b0] at u
    linear_combination u
  · have u := h.upper 29 (by decide) (by decide)
    change Y 29=0+B 21*V 8+B 22*V 7+B 23*V 6+B 24*V 5 at u
    rw [b3,h.v8,b2,h.v7,b1,b0] at u
    linear_combination u
  · have u := h.upper 28 (by decide) (by decide)
    change Y 28=0+B 20*V 8+0+B 22*V 6+0+B 24*V 4 at u
    rw [b4,h.v8,b2,b0] at u
    linear_combination u
  · have u := h.upper 27 (by decide) (by decide)
    change Y 27=0+B 19*V 8+B 20*V 7+B 21*V 6+B 22*V 5+B 23*V 4+B 24*V 3 at u
    rw [b5,h.v8,b4,h.v7,b3,b2,b1,b0] at u
    linear_combination u
  · have u := h.upper 26 (by decide) (by decide)
    change Y 26=0+B 18*V 8+0+B 20*V 6+0+B 22*V 4+0+B 24*V 2 at u
    rw [b6,h.v8,b4,b2,b0] at u
    linear_combination u
  · have u := h.upper 25 (by decide) (by decide)
    change Y 25=0+B 17*V 8+B 18*V 7+B 19*V 6+B 20*V 5+B 21*V 4+B 22*V 3+B 23*V 2+B 24*V 1 at u
    rw [b7,h.v8,b6,h.v7,b5,b4,b3,b2,b1,b0] at u
    linear_combination u
  · have u := h.upper 24 (by decide) (by decide)
    change Y 24=0+B 16*V 8+0+B 18*V 6+0+B 20*V 4+0+B 22*V 2+0+B 24*V 0 at u
    rw [b8,h.v8,b6,b4,b2,b0] at u
    linear_combination u
  · have u := h.upper 23 (by decide) (by decide)
    change Y 23=0+B 15*V 8+B 16*V 7+B 17*V 6+B 18*V 5+B 19*V 4+B 20*V 3+B 21*V 2+B 22*V 1+B 23*V 0 at u
    rw [b9,h.v8,b8,h.v7,b7,b6,b5,b4,b3,b2,b1] at u
    linear_combination u
  · have u := h.upper 22 (by decide) (by decide)
    change Y 22=0+B 14*V 8+0+B 16*V 6+0+B 18*V 4+0+B 20*V 2+0+B 22*V 0 at u
    rw [b10,h.v8,b8,b6,b4,b2] at u
    linear_combination u
  · have u := h.upper 21 (by decide) (by decide)
    change Y 21=0+B 13*V 8+B 14*V 7+B 15*V 6+B 16*V 5+B 17*V 4+B 18*V 3+B 19*V 2+B 20*V 1+B 21*V 0 at u
    rw [b11,h.v8,b10,h.v7,b9,b8,b7,b6,b5,b4,b3] at u
    linear_combination u
  · have u := h.last
    change Y 19=p+(0+B 11*V 8+B 12*V 7+B 13*V 6+B 14*V 5+B 15*V 4+B 16*V 3+B 17*V 2+B 18*V 1+B 19*V 0) at u
    rw [b13,h.v8,b12,h.v7,b11,b10,b9,b8,b7,b6,b5] at u
    linear_combination u
  · have u := h.low 10 (by decide) (by decide)
    change T 10=0+V 6*W 4+0+V 8*W 2 at u
    rw [h.w4,h.v8] at u
    linear_combination u
  · have u := h.low 9 (by decide) (by decide)
    change T 9=0+V 5*W 4+V 6*W 3+V 7*W 2+V 8*W 1 at u
    rw [h.w4,h.w3,h.v7,h.v8] at u
    linear_combination u
  · have u := h.low 8 (by decide) (by decide)
    change T 8=0+V 4*W 4+0+V 6*W 2+0+V 8*W 0 at u
    rw [h.w4,h.v8] at u
    linear_combination u
  · have u := h.low 7 (by decide) (by decide)
    change T 7=0+V 3*W 4+V 4*W 3+V 5*W 2+V 6*W 1+V 7*W 0 at u
    rw [h.w4,h.w3,h.v7] at u
    linear_combination u
  · have u := h.low 6 (by decide) (by decide)
    change T 6=0+V 2*W 4+0+V 4*W 2+0+V 6*W 0 at u
    rw [h.w4] at u
    linear_combination u
  · have u := h.low 5 (by decide) (by decide)
    change T 5=0+V 1*W 4+V 2*W 3+V 3*W 2+V 4*W 1+V 5*W 0 at u
    rw [h.w4,h.w3] at u
    linear_combination u

#print axioms Top.relations

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Window
