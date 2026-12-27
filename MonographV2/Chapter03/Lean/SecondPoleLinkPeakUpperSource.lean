import SecondPoleLinkPeakWindowTop
import SecondPoleLinkPeakExtraShape
import SecondPoleLinkCubicOriginal

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
open Polynomial OrderedB BRowBridge Window
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 20000
variable {K : Type} [Field K]

structure Grid (Y T V W P L B : ℕ→K) : Prop where
  t12 : T 12=1
  t11 : T 11=0
  t4 : T 4=0
  t0 : T 0=0
  v8 : V 8=1
  v7 : V 7=0
  w4 : W 4=1
  w3 : W 3=0
  p10 : P 10=0
  p9 : P 9=V 6*P 11
  square : ∀ k, k≤24 → B k=convolution T T 12 12 k
  low : ∀ k, 1≤k → k≤10 →
    T k=(if k≤6 then L k else 0)+convolution V W 8 4 k
  high : ∀ k, 15≤k → k≤30 →
    Y k=(if k≤23 then convolution T P 12 11 k else 0)+convolution B V 24 8 k

theorem capture {S : K≃+*K} {Y T : (DualNumber K)[X]}
    (hy : Centered (R:=DualNumber K) Y 32) {w : RowInput (DualNumber K)} (ht : SectionOK (R:=DualNumber K) Y w T)
    (hY : (secondDualGrade S).Good Y) (hT : (secondDualGrade S).Good T) :
    Grid (read Y) (read T) (read (vOf Y T)) (read (wOf Y T))
      (read (pOf Y T)) (read (lOf Y T)) (read (T*T)) := by
  let V := vOf Y T
  let W := wOf Y T
  let P := pOf Y T
  let L := lOf Y T
  let g := secondDualGrade S
  have tc := ht.cent
  have hv : Centered V 8 := v_top hy tc
  have hw : Centered W 4 := w_top hy tc
  have hb : Centered (T*T) 24 := tc.mul tc
  obtain ⟨hV,hP,hW,_⟩ := finite_high_graded_div g hy tc hY hT
  have hB := g.good_mul hT hT
  have hr : (Y%ₘT).natDegree<12 := rem_bound tc.monic tc.degree (by decide)
  have hL : L.natDegree≤6 :=
    degree_drop_of_coeff (show L.natDegree≤7 from Nat.le_of_lt_succ (l_bound hy tc)) ht.L7 (by decide)
  have hp : P.natDegree≤11 := Nat.le_of_lt_succ (p_bound tc)
  have hp' : (T*P).natDegree≤23 := natDegree_mul_le.trans (by rw [tc.degree];omega)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Window.read,tc.top];rfl
  · rw [Window.read,show T.coeff 11=0 from tc.prev (by decide),map_zero]
  · rw [Window.read,ht.z4,map_zero]
  · rw [Window.read,ht.z0,map_zero]
  · rw [Window.read,hv.top];rfl
  · rw [Window.read,show V.coeff 7=0 from hv.prev (by decide),map_zero]
  · rw [Window.read,hw.top];rfl
  · rw [Window.read,show W.coeff 3=0 from hw.prev (by decide),map_zero]
  · rw [Window.read,ht.P10,map_zero]
  · have e : P.coeff 9=V.coeff 6*P.coeff 11 := by
      unfold V P
      rw [ht.P9,ht.P11,mul_assoc]
    rw [Window.read,e]
    exact mixed hV hP 6 11
  · exact fun k hk=>product hT hT tc.degree.le tc.degree.le k hk
  · intro k _ up
    have e : L+V*W=T := modByMonic_add_div _ _
    have e' := congrArg (fun p : (DualNumber K)[X]=>p.coeff k) e.symm
    change T.coeff k=(L+V*W).coeff k at e'
    rw [coeff_add] at e'
    rw [←product hV hW hv.degree.le hw.degree.le k (by omega),Window.read,e',map_add]
    split
    · rfl
    rw [coeff_eq_zero_above hL (by omega),map_zero]
    rfl
  intro k lo up
  have e := congrArg (fun p : (DualNumber K)[X]=>p.coeff k) (v_decompose Y T)
  change (Y%ₘT+T*P+T*T*V).coeff k=Y.coeff k at e
  rw [coeff_add,coeff_add,coeff_eq_zero_of_natDegree_lt (by omega : (Y%ₘT).natDegree<k),
    zero_add] at e
  rw [←product hB hV hb.degree.le hv.degree.le k (by omega),Window.read,←e,map_add]
  split
  next h =>
    rw [←product hT hP tc.degree.le hp k h]
    rfl
  rw [coeff_eq_zero_above hp' (by omega),map_zero]
  rfl

#print axioms Grid
#print axioms capture
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 23000
open Window
variable {K : Type} [Field K]

theorem Grid.source {x : Raw K} {Y T V W P L B : ℕ→K} (h : Grid Y T V W P L B)
    (a : T 10=3/8*x.y 30*x.z+x.a) (b : T 9=3/8*x.y 29+x.b)
    (d : T 8=x.d) (e : P 11=x.e) (f : L 6=x.f) (g : L 5=x.g)
    (tag : ∀ i : Fin 31, Y i.val=x.y i*x.z^(i.val/2%2)) :
    Source x Y T V W P L := by
  have b0 : B 24=1 := by
    have u := h.square 24 (by decide)
    change B 24=(0+T 12*T 12) at u
    rw [h.t12] at u
    linear_combination u
  have b1 : B 23=0 := by
    have u := h.square 23 (by decide)
    change B 23=(0+T 11*T 12+T 12*T 11) at u
    rw [h.t11,h.t12] at u
    linear_combination u
  have b2 : B 22=2*T 10 := by
    have u := h.square 22 (by decide)
    change B 22=(0+T 10*T 12+0+T 12*T 10) at u
    rw [h.t12] at u
    linear_combination u
  have b3 : B 21=2*T 9 := by
    have u := h.square 21 (by decide)
    change B 21=(0+T 9*T 12+T 10*T 11+T 11*T 10+T 12*T 9) at u
    rw [h.t12,h.t11] at u
    linear_combination u
  have b4 : B 20=T 10^2+2*T 8 := by
    have u := h.square 20 (by decide)
    change B 20=(0+T 8*T 12+0+T 10*T 10+0+T 12*T 8) at u
    rw [h.t12] at u
    linear_combination u
  have b5 : B 19=2*T 10*T 9+2*T 7 := by
    have u := h.square 19 (by decide)
    change B 19=(0+T 7*T 12+T 8*T 11+T 9*T 10+T 10*T 9+T 11*T 8+T 12*T 7) at u
    rw [h.t12,h.t11] at u
    linear_combination u
  have b6 : B 18=2*T 10*T 8+2*T 6 := by
    have u := h.square 18 (by decide)
    change B 18=(0+T 6*T 12+0+T 8*T 10+0+T 10*T 8+0+T 12*T 6) at u
    rw [h.t12] at u
    linear_combination u
  have b7 : B 17=2*T 10*T 7+2*T 9*T 8+2*T 5 := by
    have u := h.square 17 (by decide)
    change B 17=(0+T 5*T 12+T 6*T 11+T 7*T 10+T 8*T 9+T 9*T 8+T 10*T 7+T 11*T 6+T 12*T 5) at u
    rw [h.t12,h.t11] at u
    linear_combination u
  have b8 : B 16=2*T 10*T 6+T 8^2 := by
    have u := h.square 16 (by decide)
    change B 16=(0+T 4*T 12+0+T 6*T 10+0+T 8*T 8+0+T 10*T 6+0+T 12*T 4) at u
    rw [h.t4,h.t12] at u
    linear_combination u
  have b9 : B 15=2*T 10*T 5+2*T 9*T 6+2*T 8*T 7+2*T 3 := by
    have u := h.square 15 (by decide)
    change B 15=(0+T 3*T 12+T 4*T 11+T 5*T 10+T 6*T 9+T 7*T 8+T 8*T 7+T 9*T 6+T 10*T 5+T 11*T 4+T 12*T 3) at u
    rw [h.t12,h.t4,h.t11] at u
    linear_combination u
  have b10 : B 14=2*T 2+2*T 8*T 6 := by
    have u := h.square 14 (by decide)
    change B 14=(0+T 2*T 12+0+T 4*T 10+0+T 6*T 8+0+T 8*T 6+0+T 10*T 4+0+T 12*T 2) at u
    rw [h.t12,h.t4] at u
    linear_combination u
  have b11 : B 13=2*T 1+2*T 10*T 3+2*T 8*T 5+2*T 7*T 6 := by
    have u := h.square 13 (by decide)
    change B 13=(0+T 1*T 12+T 2*T 11+T 3*T 10+T 4*T 9+T 5*T 8+T 6*T 7+T 7*T 6+T 8*T 5+T 9*T 4+T 10*T 3+T 11*T 2+T 12*T 1) at u
    rw [h.t12,h.t11,h.t4] at u
    linear_combination u
  have b12 : B 12=2*T 2*T 10+T 6^2 := by
    have u := h.square 12 (by decide)
    change B 12=(0+T 0*T 12+0+T 2*T 10+0+T 4*T 8+0+T 6*T 6+0+T 8*T 4+0+T 10*T 2+0+T 12*T 0) at u
    rw [h.t0,h.t12,h.t4] at u
    linear_combination u
  have b13 : B 11=2*T 2*T 9+2*T 1*T 10+2*T 8*T 3+2*T 6*T 5 := by
    have u := h.square 11 (by decide)
    change B 11=(0+T 0*T 11+T 1*T 10+T 2*T 9+T 3*T 8+T 4*T 7+T 5*T 6+T 6*T 5+T 7*T 4+T 8*T 3+T 9*T 2+T 10*T 1+T 11*T 0) at u
    rw [h.t0,h.t11,h.t4] at u
    linear_combination u
  have b14 : B 10=2*T 2*T 8 := by
    have u := h.square 10 (by decide)
    change B 10=(0+T 0*T 10+0+T 2*T 8+0+T 4*T 6+0+T 6*T 4+0+T 8*T 2+0+T 10*T 0) at u
    rw [h.t0,h.t4] at u
    linear_combination u
  have b15 : B 9=2*T 2*T 7+2*T 1*T 8+2*T 6*T 3 := by
    have u := h.square 9 (by decide)
    change B 9=(0+T 0*T 9+T 1*T 8+T 2*T 7+T 3*T 6+T 4*T 5+T 5*T 4+T 6*T 3+T 7*T 2+T 8*T 1+T 9*T 0) at u
    rw [h.t0,h.t4] at u
    linear_combination u
  have b16 : B 8=2*T 2*T 6 := by
    have u := h.square 8 (by decide)
    change B 8=(0+T 0*T 8+0+T 2*T 6+0+T 4*T 4+0+T 6*T 2+0+T 8*T 0) at u
    rw [h.t0,h.t4] at u
    linear_combination u
  have b17 : B 7=2*T 2*T 5+2*T 1*T 6 := by
    have u := h.square 7 (by decide)
    change B 7=(0+T 0*T 7+T 1*T 6+T 2*T 5+T 3*T 4+T 4*T 3+T 5*T 2+T 6*T 1+T 7*T 0) at u
    rw [h.t0,h.t4] at u
    linear_combination u
  refine ⟨a,b,d,e,h.p10,h.p9,f,g,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have e := tag 30
    change Y 30=x.y 30*x.z^1 at e
    rwa [pow_one] at e
  · have e := tag 29
    change Y 29=x.y 29*x.z^0 at e
    rwa [pow_zero,mul_one] at e
  · have e := tag 28
    change Y 28=x.y 28*x.z^0 at e
    rwa [pow_zero,mul_one] at e
  · have e := tag 27
    change Y 27=x.y 27*x.z^1 at e
    rwa [pow_one] at e
  · have e := tag 26
    change Y 26=x.y 26*x.z^1 at e
    rwa [pow_one] at e
  · have e := tag 25
    change Y 25=x.y 25*x.z^0 at e
    rwa [pow_zero,mul_one] at e
  · have e := tag 24
    change Y 24=x.y 24*x.z^0 at e
    rwa [pow_zero,mul_one] at e
  · have e := tag 23
    change Y 23=x.y 23*x.z^1 at e
    rwa [pow_one] at e
  · have e := tag 22
    change Y 22=x.y 22*x.z^1 at e
    rwa [pow_one] at e
  · have e := tag 21
    change Y 21=x.y 21*x.z^0 at e
    rwa [pow_zero,mul_one] at e
  · have e := tag 20
    change Y 20=x.y 20*x.z^0 at e
    rwa [pow_zero,mul_one] at e
  · have e := tag 19
    change Y 19=x.y 19*x.z^1 at e
    rwa [pow_one] at e
  · have e := tag 18
    change Y 18=x.y 18*x.z^1 at e
    rwa [pow_one] at e
  · have e := tag 17
    change Y 17=x.y 17*x.z^0 at e
    rwa [pow_zero,mul_one] at e
  · have e := tag 16
    change Y 16=x.y 16*x.z^0 at e
    rwa [pow_zero,mul_one] at e
  · have e := tag 15
    change Y 15=x.y 15*x.z^1 at e
    rwa [pow_one] at e
  · have u := h.high 30 (by decide) (by decide)
    change Y 30=0+(0+B 22*V 8+0+B 24*V 6) at u
    rw [b2,h.v8,b0] at u
    linear_combination u
  · have u := h.high 29 (by decide) (by decide)
    change Y 29=0+(0+B 21*V 8+B 22*V 7+B 23*V 6+B 24*V 5) at u
    rw [b3,h.v8,b2,h.v7,b1,b0] at u
    linear_combination u
  · have u := h.high 28 (by decide) (by decide)
    change Y 28=0+(0+B 20*V 8+0+B 22*V 6+0+B 24*V 4) at u
    rw [b4,h.v8,b2,b0] at u
    linear_combination u
  · have u := h.high 27 (by decide) (by decide)
    change Y 27=0+(0+B 19*V 8+B 20*V 7+B 21*V 6+B 22*V 5+B 23*V 4+B 24*V 3) at u
    rw [b5,h.v8,b4,h.v7,b3,b2,b1,b0] at u
    linear_combination u
  · have u := h.high 26 (by decide) (by decide)
    change Y 26=0+(0+B 18*V 8+0+B 20*V 6+0+B 22*V 4+0+B 24*V 2) at u
    rw [b6,h.v8,b4,b2,b0] at u
    linear_combination u
  · have u := h.high 25 (by decide) (by decide)
    change Y 25=0+(0+B 17*V 8+B 18*V 7+B 19*V 6+B 20*V 5+B 21*V 4+B 22*V 3+B 23*V 2+B 24*V 1) at u
    rw [b7,h.v8,b6,h.v7,b5,b4,b3,b2,b1,b0] at u
    linear_combination u
  · have u := h.high 24 (by decide) (by decide)
    change Y 24=0+(0+B 16*V 8+0+B 18*V 6+0+B 20*V 4+0+B 22*V 2+0+B 24*V 0) at u
    rw [b8,h.v8,b6,b4,b2,b0] at u
    linear_combination u
  · have u := h.high 23 (by decide) (by decide)
    change Y 23=(0+T 12*P 11)+(0+B 15*V 8+B 16*V 7+B 17*V 6+B 18*V 5+B 19*V 4+B 20*V 3+B 21*V 2+B 22*V 1+B 23*V 0) at u
    rw [h.t12,b9,h.v8,b8,h.v7,b7,b6,b5,b4,b3,b2,b1] at u
    linear_combination u
  · have u := h.high 22 (by decide) (by decide)
    change Y 22=(0+0+T 12*P 10)+(0+B 14*V 8+0+B 16*V 6+0+B 18*V 4+0+B 20*V 2+0+B 22*V 0) at u
    rw [h.t12,b10,h.v8,b8,b6,b4,b2] at u
    linear_combination u
  · have u := h.high 21 (by decide) (by decide)
    change Y 21=(0+T 10*P 11+T 11*P 10+T 12*P 9)+(0+B 13*V 8+B 14*V 7+B 15*V 6+B 16*V 5+B 17*V 4+B 18*V 3+B 19*V 2+B 20*V 1+B 21*V 0) at u
    rw [h.t11,h.t12,b11,h.v8,b10,h.v7,b9,b8,b7,b6,b5,b4,b3] at u
    linear_combination u
  · have u := h.high 20 (by decide) (by decide)
    change Y 20=(0+0+T 10*P 10+0+T 12*P 8)+(0+B 12*V 8+0+B 14*V 6+0+B 16*V 4+0+B 18*V 2+0+B 20*V 0) at u
    rw [h.t12,b12,h.v8,b10,b8,b6,b4] at u
    linear_combination u
  · have u := h.high 19 (by decide) (by decide)
    change Y 19=(0+T 8*P 11+T 9*P 10+T 10*P 9+T 11*P 8+T 12*P 7)+(0+B 11*V 8+B 12*V 7+B 13*V 6+B 14*V 5+B 15*V 4+B 16*V 3+B 17*V 2+B 18*V 1+B 19*V 0) at u
    rw [h.t11,h.t12,b13,h.v8,b12,h.v7,b11,b10,b9,b8,b7,b6,b5] at u
    linear_combination u
  · have u := h.high 18 (by decide) (by decide)
    change Y 18=(0+0+T 8*P 10+0+T 10*P 8+0+T 12*P 6)+(0+B 10*V 8+0+B 12*V 6+0+B 14*V 4+0+B 16*V 2+0+B 18*V 0) at u
    rw [h.t12,b14,h.v8,b12,b10,b8,b6] at u
    linear_combination u
  · have u := h.high 17 (by decide) (by decide)
    change Y 17=(0+T 6*P 11+T 7*P 10+T 8*P 9+T 9*P 8+T 10*P 7+T 11*P 6+T 12*P 5)+(0+B 9*V 8+B 10*V 7+B 11*V 6+B 12*V 5+B 13*V 4+B 14*V 3+B 15*V 2+B 16*V 1+B 17*V 0) at u
    rw [h.t11,h.t12,b15,h.v8,b14,h.v7,b13,b12,b11,b10,b9,b8,b7] at u
    linear_combination u
  · have u := h.high 16 (by decide) (by decide)
    change Y 16=(0+0+T 6*P 10+0+T 8*P 8+0+T 10*P 6+0+T 12*P 4)+(0+B 8*V 8+0+B 10*V 6+0+B 12*V 4+0+B 14*V 2+0+B 16*V 0) at u
    rw [h.t12,b16,h.v8,b14,b12,b10,b8] at u
    linear_combination u
  · have u := h.high 15 (by decide) (by decide)
    change Y 15=(0+T 4*P 11+T 5*P 10+T 6*P 9+T 7*P 8+T 8*P 7+T 9*P 6+T 10*P 5+T 11*P 4+T 12*P 3)+(0+B 7*V 8+B 8*V 7+B 9*V 6+B 10*V 5+B 11*V 4+B 12*V 3+B 13*V 2+B 14*V 1+B 15*V 0) at u
    rw [h.t4,h.t11,h.t12,b17,h.v8,b16,h.v7,b15,b14,b13,b12,b11,b10,b9] at u
    linear_combination u
  · have u := h.low 10 (by decide) (by decide)
    change T 10=0+(0+V 6*W 4+0+V 8*W 2) at u
    rw [h.w4,h.v8] at u
    linear_combination u
  · have u := h.low 9 (by decide) (by decide)
    change T 9=0+(0+V 5*W 4+V 6*W 3+V 7*W 2+V 8*W 1) at u
    rw [h.w4,h.w3,h.v7,h.v8] at u
    linear_combination u
  · have u := h.low 8 (by decide) (by decide)
    change T 8=0+(0+V 4*W 4+0+V 6*W 2+0+V 8*W 0) at u
    rw [h.w4,h.v8] at u
    linear_combination u
  · have u := h.low 7 (by decide) (by decide)
    change T 7=0+(0+V 3*W 4+V 4*W 3+V 5*W 2+V 6*W 1+V 7*W 0) at u
    rw [h.w4,h.w3,h.v7] at u
    linear_combination u
  · have u := h.low 6 (by decide) (by decide)
    change T 6=L 6+(0+V 2*W 4+0+V 4*W 2+0+V 6*W 0) at u
    rw [h.w4] at u
    linear_combination u
  · have u := h.low 5 (by decide) (by decide)
    change T 5=L 5+(0+V 1*W 4+V 2*W 3+V 3*W 2+V 4*W 1+V 5*W 0) at u
    rw [h.w4,h.w3] at u
    linear_combination u
  · have u := h.low 4 (by decide) (by decide)
    change T 4=L 4+(0+V 0*W 4+0+V 2*W 2+0+V 4*W 0) at u
    rw [h.t4,h.w4] at u
    linear_combination u
  · have u := h.low 3 (by decide) (by decide)
    change T 3=L 3+(0+V 0*W 3+V 1*W 2+V 2*W 1+V 3*W 0) at u
    rw [h.w3] at u
    linear_combination u
  · have u := h.low 2 (by decide) (by decide)
    change T 2=L 2+(0+V 0*W 2+0+V 2*W 0) at u
    linear_combination u
  · have u := h.low 1 (by decide) (by decide)
    change T 1=L 1+(0+V 0*W 1+V 1*W 0) at u
    linear_combination u

#print axioms Grid.source

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
