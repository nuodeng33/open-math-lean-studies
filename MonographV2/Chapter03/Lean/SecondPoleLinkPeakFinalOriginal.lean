import SecondPoleLinkPeakExtraFinalView1
import SecondPoleLinkPeakLowerPair
import SecondPoleLinkShiftGrade
import SecondPoleLinkShiftThird
import SecondPoleLinkPeakExtraFinalRow

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Final
open Polynomial OrderedB BRowBridge Window
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 20000
variable {K : Type} [Field K]

theorem quotient_tail {S : K≃+*K} {Y T : (DualNumber K)[X]}
    (hy : Centered (R:=DualNumber K) Y 32)
    {w : RowInput (DualNumber K)} (ht : SectionOK (R:=DualNumber K) Y w T)
    (hY : (secondDualGrade S).Good Y) (hT : (secondDualGrade S).Good T) :
    Tail (read T) (read (vOf Y T)) (read (pOf Y T)) (read (Y/ₘT)) := by
  let V := vOf Y T
  let P := pOf Y T
  let Q := Y/ₘT
  let t := read T
  let v := read V
  let p := read P
  let q := read Q
  have hv := v_top hy ht.cent
  have hV := (finite_high_graded_div (secondDualGrade S) hy ht.cent hY hT).1
  have e : Q=P+T*V := (modByMonic_add_div _ _).symm
  have e' (j : ℕ) (hj : j≤20) : q j=p j+convolution t v 12 8 j := by
    rw [←product hT hV ht.cent.degree.le hv.degree.le j hj,
      show q j=pick j (Q.coeff j) from rfl,e,coeff_add,map_add]
    rfl
  have z : t 0=0 := by unfold t Window.read;rw [ht.z0,map_zero]
  constructor
  · have u := e' 2 (by decide)
    change q 2=p 2+(0+t 0*v 2+0+t 2*v 0) at u
    rw [z,zero_mul,zero_add,zero_add,zero_add] at u
    exact u
  have u := e' 1 (by decide)
  change q 1=p 1+(0+t 0*v 1+t 1*v 0) at u
  rw [z,zero_mul,zero_add,zero_add] at u
  exact u

#print axioms quotient_tail

variable {R : Type} [CommRing R]

theorem product_quart {W : R[X]} (hw : Centered W 4) (P : R[X]) (j : ℕ)
    (lo : 3≤j) :
    (W*P).coeff j=W.coeff 0*P.coeff j+W.coeff 1*P.coeff (j-1)+
      W.coeff 2*P.coeff (j-2)+(if 4≤j then P.coeff (j-4) else 0) := by
  have step : ((X:R[X])*P).coeff j=P.coeff (j-1) := by
    rw [show (X:R[X])*P=X^1*P by rw [pow_one],coeff_X_pow_mul',ite_eq_left (by omega)]
  conv_lhs => rw [w_expand hw]
  rw [add_mul,add_mul,add_mul,coeff_add,coeff_add,coeff_add,
    mul_assoc,mul_assoc,coeff_C_mul,coeff_C_mul,coeff_C_mul,
    coeff_X_pow_mul',coeff_X_pow_mul',ite_eq_left (by omega : 2≤j),
    step]
  ring

theorem product_origin (Q V P : R[X]) (j : ℕ) (lo : 3≤j) :
    (Q*shiftOrigin V P).coeff j=
      -(P.coeff 11)*Q.coeff (j-3)-(P.coeff 8-V.coeff 5*P.coeff 11)*Q.coeff j := by
  rw [shiftOrigin,mul_sub,coeff_sub,mul_comm Q (C _*X^3),mul_assoc,coeff_C_mul,
    coeff_X_pow_mul',ite_eq_left lo,mul_comm Q (C _),coeff_C_mul]

#print axioms product_quart
#print axioms product_origin
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Final

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Final
open Polynomial OrderedB BRowBridge Window
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 20000
variable {K : Type} [Field K]
variable {R : Type} [CommRing R]

theorem first_coeff {W : R[X]} (hw : Centered W 4) (T V P : R[X])
    (j : ℕ) (lo : 3≤j) :
    (shiftFirst T V W P).coeff j=
    -(W.coeff 0*P.coeff j+W.coeff 1*P.coeff (j-1)+W.coeff 2*P.coeff (j-2)+
      (if 4≤j then P.coeff (j-4) else 0))+
      P.coeff 11*T.coeff (j-3)+(P.coeff 8-V.coeff 5*P.coeff 11)*T.coeff j := by
  rw [shiftFirst,coeff_sub,coeff_sub,coeff_zero,product_quart hw _ _ lo,product_origin _ _ _ j lo]
  ring

theorem second_coeff {W : R[X]} (hw : Centered W 4) (V P L : R[X])
    (j : ℕ) (lo : 3≤j) :
    (shiftNext V W P L).coeff j=
    -(W.coeff 0*L.coeff j+W.coeff 1*L.coeff (j-1)+W.coeff 2*L.coeff (j-2)+
      (if 4≤j then L.coeff (j-4) else 0))+
      P.coeff 11*W.coeff (j-3)+(P.coeff 8-V.coeff 5*P.coeff 11)*W.coeff j := by
  rw [shiftNext,coeff_sub,coeff_sub,coeff_zero,product_quart hw _ _ lo,product_origin _ _ _ j lo]
  ring

theorem column_coeff (T P : R[X]) (j k : ℕ) (h : k+1≤j) :
    (shiftColumn T P k).coeff j=
      -P.coeff (j-(k+1))+P.coeff 11*T.coeff (j-k) := by
  rw [shiftColumn,coeff_add,coeff_sub,coeff_zero,coeff_C_mul,coeff_X_pow_mul',
    ite_eq_left h,coeff_X_pow_mul',ite_eq_left (by omega),zero_sub]

theorem cross_coeff (V W P L : R[X]) (j k : ℕ) (h : k+1<j) :
    (shiftCross V W P L k).coeff j=
      -2*L.coeff (j-(k+1))+P.coeff 11*W.coeff (j-k)+
      (if j=k+4 then P.coeff 11 else 0) := by
  rw [shiftCross,coeff_sub,coeff_add,coeff_sub,coeff_zero,coeff_C_mul,coeff_C_mul,
    coeff_X_pow_mul',ite_eq_left h.le,coeff_X_pow_mul',ite_eq_left (by omega),
    coeff_X_pow_mul',ite_eq_left h.le,shiftOrigin,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_C]
  split_ifs <;> first | omega | ring

#print axioms first_coeff
#print axioms second_coeff
#print axioms column_coeff
#print axioms cross_coeff
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Final


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Final
noncomputable section
set_option maxHeartbeats 4700000
set_option maxRecDepth 23000
open Polynomial OrderedB BRowBridge Window TrivSqZeroExt
variable {K : Type} [Field K]

theorem proof6 {S : K≃+*K} {Y T : (DualNumber K)[X]}
    (hy : Centered (R:=DualNumber K) Y 32)
    {w : RowInput (DualNumber K)} (ht : SectionOK (R:=DualNumber K) Y w T)
    (hY : (secondDualGrade S).Good Y) (hT : (secondDualGrade S).Good T)
    (er : w.r.fst=0)
    (hz : cut (vOf Y T) (Y%ₘdFactor T (wOf Y T) w.t w.c w.s w.r) 6=0) :
    row6 (read T) (read (vOf Y T)) (read (wOf Y T)) (read (pOf Y T)) (read (lOf Y T)) (read (Y%ₘT)) w.t.fst w.c.fst w.s.fst=0 := by
  let V := vOf Y T
  let W := wOf Y T
  let P := pOf Y T
  let L := lOf Y T
  have hw : Centered (R:=DualNumber K) W 4 := w_top hy ht.cent
  have z9 : P.coeff 9=V.coeff 6*P.coeff 11 := by
    unfold P V
    rw [ht.P9,ht.P11,mul_assoc]
  have w3 : W.coeff 3=0 := hw.prev (by decide)
  have off (k : ℕ) (h : 4<k) : W.coeff k=0 := coeff_eq_zero_above hw.degree.le h
  have lx : L.coeff 8=0 := coeff_eq_zero_of_natDegree_lt (l_bound hy ht.cent)
  have l7 : L.coeff 7=0 := ht.L7
  have t4 : T.coeff 4=0 := ht.z4
  have t0 : T.coeff 0=0 := ht.z0
  have e := shift_cut_pair hy ht.cent ht.L7 ht.P10 z9 w.t w.c w.s w.r 6 (by decide)
  dsimp only at e
  rw [hz] at e
  simp only [cut] at e
  rw [first_coeff hw T V P 6 (by decide),
    second_coeff hw V P L 6 (by decide),
    column_coeff T P 6 1 (by decide),
    cross_coeff V W P L 6 1 (by decide),
    column_coeff T P 6 0 (by decide),
    cross_coeff V W P L 6 0 (by decide),
    first_coeff hw T V P 8 (by decide),
    second_coeff hw V P L 8 (by decide),
    column_coeff T P 8 1 (by decide),
    cross_coeff V W P L 8 1 (by decide),
    column_coeff T P 8 0 (by decide),
    cross_coeff V W P L 8 0 (by decide)] at e
  norm_num [shiftPair,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_X_pow_mul',coeff_X_mul] at e
  simp only [l7,lx,off 5 (by decide),off 8 (by decide),off 7 (by decide),off 6 (by decide),w3] at e
  have b := congrArg TrivSqZeroExt.fst e
  obtain ⟨hv0,hp,hw0,hl⟩ := finite_high_graded_div (secondDualGrade S) hy ht.cent hY hT
  have V3 : (V.coeff 3).fst=0 := (hv0 3).1
  have V5 : (V.coeff 5).fst=0 := (hv0 5).1
  have P5 : (P.coeff 5).fst=0 := (hp 5).1
  have P7 : (P.coeff 7).fst=0 := (hp 7).1
  have P11 : (P.coeff 11).fst=0 := (hp 11).1
  have W1 : (W.coeff 1).fst=0 := (hw0 1).1
  have L5 : (L.coeff 5).fst=0 := (hl 5).1
  have T3 : (T.coeff 3).fst=0 := (hT 3).1
  have T5 : (T.coeff 5).fst=0 := (hT 5).1
  have T7 : (T.coeff 7).fst=0 := (hT 7).1
  simp only [fst_sub,
    fst_add,
    fst_mul,
    fst_neg,
    fst_zero,
    fst_pow,
    show (2:DualNumber K).fst=(2:K) from rfl,
    show (3:DualNumber K).fst=(3:K) from rfl] at b
  repeat first
    | rw [er] at b
    | rw [V3] at b
    | rw [V5] at b
    | rw [P5] at b
    | rw [P7] at b
    | rw [P11] at b
    | rw [W1] at b
    | rw [L5] at b
    | rw [T3] at b
    | rw [T5] at b
    | rw [T7] at b
  simp only [mul_zero,zero_mul,add_zero] at b
  unfold row6
  unfold termO6 termT6 termD6 termC6 termU6 termS6 termM6 termB6 termL6 termG6
  have get (a : (DualNumber K)[X]) (i : ℕ) :
    read a i=(if i%2=0 then (a.coeff i).fst else (a.coeff i).snd) := rfl
  norm_num [get]
  linear_combination -b

#print axioms proof6

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Final

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Final
noncomputable section
set_option maxHeartbeats 4700000
set_option maxRecDepth 23000
open Polynomial OrderedB BRowBridge Window TrivSqZeroExt
variable {K : Type} [Field K]

theorem proof5 {S : K≃+*K} {Y T : (DualNumber K)[X]}
    (hy : Centered (R:=DualNumber K) Y 32)
    {w : RowInput (DualNumber K)} (ht : SectionOK (R:=DualNumber K) Y w T)
    (hY : (secondDualGrade S).Good Y) (hT : (secondDualGrade S).Good T)
    (et : w.t.snd=0) (ec : w.c.snd=0) (es : w.s.snd=0) (er : w.r.fst=0)
    (hz : cut (vOf Y T) (Y%ₘdFactor T (wOf Y T) w.t w.c w.s w.r) 5=0) :
    row5 (read T) (read (vOf Y T)) (read (wOf Y T)) (read (pOf Y T)) (read (lOf Y T)) (read (Y%ₘT)) w.t.fst w.c.fst w.s.fst w.r.snd=0 := by
  let V := vOf Y T
  let W := wOf Y T
  let P := pOf Y T
  let L := lOf Y T
  have hw : Centered (R:=DualNumber K) W 4 := w_top hy ht.cent
  have z9 : P.coeff 9=V.coeff 6*P.coeff 11 := by
    unfold P V
    rw [ht.P9,ht.P11,mul_assoc]
  have w3 : W.coeff 3=0 := hw.prev (by decide)
  have off (k : ℕ) (h : 4<k) : W.coeff k=0 := coeff_eq_zero_above hw.degree.le h
  have lx : L.coeff 8=0 := coeff_eq_zero_of_natDegree_lt (l_bound hy ht.cent)
  have l7 : L.coeff 7=0 := ht.L7
  have t4 : T.coeff 4=0 := ht.z4
  have t0 : T.coeff 0=0 := ht.z0
  have e := shift_cut_pair hy ht.cent ht.L7 ht.P10 z9 w.t w.c w.s w.r 5 (by decide)
  dsimp only at e
  rw [hz] at e
  simp only [cut] at e
  rw [first_coeff hw T V P 5 (by decide),
    second_coeff hw V P L 5 (by decide),
    column_coeff T P 5 1 (by decide),
    cross_coeff V W P L 5 1 (by decide),
    column_coeff T P 5 0 (by decide),
    cross_coeff V W P L 5 0 (by decide),
    first_coeff hw T V P 8 (by decide),
    second_coeff hw V P L 8 (by decide),
    column_coeff T P 8 1 (by decide),
    cross_coeff V W P L 8 1 (by decide),
    column_coeff T P 8 0 (by decide),
    cross_coeff V W P L 8 0 (by decide)] at e
  norm_num [shiftPair,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_X_pow_mul',coeff_X_mul] at e
  simp only [l7,lx,off 5 (by decide),off 8 (by decide),off 7 (by decide),t4,hw.top] at e
  have b := congrArg TrivSqZeroExt.snd e
  obtain ⟨hv0,hp,hw0,hl⟩ := finite_high_graded_div (secondDualGrade S) hy ht.cent hY hT
  have V3 : (V.coeff 3).fst=0 := (hv0 3).1
  have V5 : (V.coeff 5).fst=0 := (hv0 5).1
  have P1 : (P.coeff 1).fst=0 := (hp 1).1
  have P3 : (P.coeff 3).fst=0 := (hp 3).1
  have P5 : (P.coeff 5).fst=0 := (hp 5).1
  have P7 : (P.coeff 7).fst=0 := (hp 7).1
  have P11 : (P.coeff 11).fst=0 := (hp 11).1
  have W1 : (W.coeff 1).fst=0 := (hw0 1).1
  have L1 : (L.coeff 1).fst=0 := (hl 1).1
  have L3 : (L.coeff 3).fst=0 := (hl 3).1
  have L5 : (L.coeff 5).fst=0 := (hl 5).1
  have T5 : (T.coeff 5).fst=0 := (hT 5).1
  have T7 : (T.coeff 7).fst=0 := (hT 7).1
  simp only [fst_sub,
    fst_add,
    fst_mul,
    fst_neg,
    fst_zero,
    snd_zero,
    snd_sub,
    snd_add,
    snd_neg,
    pow_succ,
    pow_zero,
    snd_one,
    fst_one,
    show ∀ x y : DualNumber K, (x*y).snd=x.fst*y.snd+x.snd*y.fst from fun _ _ => rfl,
    show (2:DualNumber K).fst=(2:K) from rfl,
    show (2:DualNumber K).snd=0 from rfl,
    show (3:DualNumber K).fst=(3:K) from rfl,
    show (3:DualNumber K).snd=0 from rfl] at b
  repeat first
    | rw [et] at b
    | rw [ec] at b
    | rw [es] at b
    | rw [er] at b
    | rw [V3] at b
    | rw [V5] at b
    | rw [P1] at b
    | rw [P3] at b
    | rw [P5] at b
    | rw [P7] at b
    | rw [P11] at b
    | rw [W1] at b
    | rw [L1] at b
    | rw [L3] at b
    | rw [L5] at b
    | rw [T5] at b
    | rw [T7] at b
  simp only [mul_zero,zero_mul,mul_one,one_mul,zero_add,add_zero] at b
  unfold row5
  unfold termO5 termT5 termD5 termC5 termU5 termV5 termS5 termR5 termM5 termN5 termZ5 termB5 termL5 termG5
  have get (a : (DualNumber K)[X]) (i : ℕ) :
    read a i=(if i%2=0 then (a.coeff i).fst else (a.coeff i).snd) := rfl
  norm_num [get]
  linear_combination -b

#print axioms proof5

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Final

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Final
noncomputable section
set_option maxHeartbeats 4700000
set_option maxRecDepth 23000
open Polynomial OrderedB BRowBridge Window TrivSqZeroExt
variable {K : Type} [Field K]

theorem proof3 {S : K≃+*K} {Y T : (DualNumber K)[X]}
    (hy : Centered (R:=DualNumber K) Y 32)
    {w : RowInput (DualNumber K)} (ht : SectionOK (R:=DualNumber K) Y w T)
    (hY : (secondDualGrade S).Good Y) (hT : (secondDualGrade S).Good T)
    (et : w.t.snd=0) (ec : w.c.snd=0) (es : w.s.snd=0) (er : w.r.fst=0)
    (hz : cut (vOf Y T) (Y%ₘdFactor T (wOf Y T) w.t w.c w.s w.r) 3=0) :
    raw3 (read T) (read (vOf Y T)) (read (wOf Y T)) (read (pOf Y T)) (read (lOf Y T)) (read (Y%ₘT)) w.t.fst w.c.fst w.s.fst w.r.snd=0 := by
  let V := vOf Y T
  let W := wOf Y T
  let P := pOf Y T
  let L := lOf Y T
  have hw : Centered (R:=DualNumber K) W 4 := w_top hy ht.cent
  have z9 : P.coeff 9=V.coeff 6*P.coeff 11 := by
    unfold P V
    rw [ht.P9,ht.P11,mul_assoc]
  have w3 : W.coeff 3=0 := hw.prev (by decide)
  have off (k : ℕ) (h : 4<k) : W.coeff k=0 := coeff_eq_zero_above hw.degree.le h
  have lx : L.coeff 8=0 := coeff_eq_zero_of_natDegree_lt (l_bound hy ht.cent)
  have l7 : L.coeff 7=0 := ht.L7
  have t4 : T.coeff 4=0 := ht.z4
  have t0 : T.coeff 0=0 := ht.z0
  have e := shift_cut_third hy ht.cent ht.L7 ht.P10 z9 w.t w.c w.s w.r
  dsimp only at e
  rw [hz] at e
  simp only [cut] at e
  rw [first_coeff hw T V P 3 (by decide),
    second_coeff hw V P L 3 (by decide),
    column_coeff T P 3 1 (by decide),
    cross_coeff V W P L 3 1 (by decide),
    column_coeff T P 3 0 (by decide),
    cross_coeff V W P L 3 0 (by decide),
    first_coeff hw T V P 8 (by decide),
    second_coeff hw V P L 8 (by decide),
    column_coeff T P 8 1 (by decide),
    cross_coeff V W P L 8 1 (by decide),
    column_coeff T P 8 0 (by decide),
    cross_coeff V W P L 8 0 (by decide)] at e
  norm_num [coeff_X_pow_mul',coeff_X_mul] at e
  simp only [l7,lx,off 5 (by decide),off 8 (by decide),off 7 (by decide),t0,w3] at e
  have b := congrArg TrivSqZeroExt.snd e
  obtain ⟨hv0,hp,hw0,hl⟩ := finite_high_graded_div (secondDualGrade S) hy ht.cent hY hT
  have V1 : (V.coeff 1).fst=0 := (hv0 1).1
  have V3 : (V.coeff 3).fst=0 := (hv0 3).1
  have V5 : (V.coeff 5).fst=0 := (hv0 5).1
  have P1 : (P.coeff 1).fst=0 := (hp 1).1
  have P3 : (P.coeff 3).fst=0 := (hp 3).1
  have P7 : (P.coeff 7).fst=0 := (hp 7).1
  have P11 : (P.coeff 11).fst=0 := (hp 11).1
  have W1 : (W.coeff 1).fst=0 := (hw0 1).1
  have L1 : (L.coeff 1).fst=0 := (hl 1).1
  have L3 : (L.coeff 3).fst=0 := (hl 3).1
  have T3 : (T.coeff 3).fst=0 := (hT 3).1
  have T5 : (T.coeff 5).fst=0 := (hT 5).1
  have T7 : (T.coeff 7).fst=0 := (hT 7).1
  simp only [fst_sub,
    fst_add,
    fst_mul,
    fst_neg,
    fst_zero,
    snd_zero,
    snd_sub,
    snd_add,
    snd_neg,
    pow_succ,
    pow_zero,
    snd_one,
    fst_one,
    show ∀ x y : DualNumber K, (x*y).snd=x.fst*y.snd+x.snd*y.fst from fun _ _ => rfl,
    show (2:DualNumber K).fst=(2:K) from rfl,
    show (2:DualNumber K).snd=0 from rfl,
    show (3:DualNumber K).fst=(3:K) from rfl,
    show (3:DualNumber K).snd=0 from rfl,
    show (4:DualNumber K).fst=(4:K) from rfl,
    show (4:DualNumber K).snd=0 from rfl] at b
  repeat first
    | rw [et] at b
    | rw [ec] at b
    | rw [es] at b
    | rw [er] at b
    | rw [V1] at b
    | rw [V3] at b
    | rw [V5] at b
    | rw [P1] at b
    | rw [P3] at b
    | rw [P7] at b
    | rw [P11] at b
    | rw [W1] at b
    | rw [L1] at b
    | rw [L3] at b
    | rw [T3] at b
    | rw [T5] at b
    | rw [T7] at b
  simp only [mul_zero,zero_mul,one_mul,zero_add,add_zero] at b
  unfold raw3
  have get (a : (DualNumber K)[X]) (i : ℕ) :
    read a i=(if i%2=0 then (a.coeff i).fst else (a.coeff i).snd) := rfl
  norm_num [get]
  linear_combination -b

#print axioms proof3

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Final


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

namespace SecondWide
open SecondPole.Final

def preY : ℕ→PencilSource := Window.read secondOriginalDualTarget
def preT : ℕ→PencilSource := Window.read (sectionT secondOriginalDualTarget secondOriginalDualRow)
def preV : ℕ→PencilSource := Window.read (secV secondOriginalDualTarget secondOriginalDualRow)
def preW : ℕ→PencilSource := Window.read (secW secondOriginalDualTarget secondOriginalDualRow)
def preP : ℕ→PencilSource :=
  let Y := secondOriginalDualTarget
  Window.read (pOf Y (sectionT Y secondOriginalDualRow))
def preL : ℕ→PencilSource :=
  let Y := secondOriginalDualTarget
  Window.read (lOf Y (sectionT Y secondOriginalDualRow))
def preO : ℕ→PencilSource :=
  let Y := secondOriginalDualTarget
  Window.read (Y%ₘsectionT Y secondOriginalDualRow)

theorem residual_rows :
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    row6 preT preV preW preP preL preO z.t z.c z.s=0 ∧
    row5 preT preV preW preP preL preO z.t z.c z.s u.r=0 ∧
    row3 preT preV preW preP preL preO z.t z.c z.s u.r=0 := by
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  obtain ⟨hy,hY,hT⟩ := second_upper_grade
  have h : SectionOK Y w T := sectionT_ok hy _
  obtain ⟨_,_,_,_,_,_,et,_,ec,es,er⟩ := second_original_colors
  have vanish (j : ℕ) (hj : j=6 ∨ j=5 ∨ j=3) :
      cut (vOf Y T) (Y%ₘdFactor T (wOf Y T) w.t w.c w.s w.r) j=0 := by
    have r : (secRsub Y w).coeff j=0 := by
      rcases hj with rfl|rfl|rfl
      · exact congrFun secondOriginalDual_rows_zero (8:Fin 11)
      · exact congrFun secondOriginalDual_rows_zero (9:Fin 11)
      exact congrFun secondOriginalDual_rows_zero (10:Fin 11)
    rw [secRsub,coeff_sub,coeff_C_mul,finite_low_selected_C_coeff w j (by omega)] at r
    exact r
  have a := proof6 hy h hY hT er (vanish 6 (by decide))
  have b := proof5 hy h hY hT et ec es er (vanish 5 (by decide))
  have c := proof3 hy h hY hT et ec es er (vanish 3 (by decide))
  refine ⟨a,b,?_⟩
  rw [corrected_row]
  change row6 preT preV preW preP preL preO secondOriginalEvenRow.t
    secondOriginalEvenRow.c secondOriginalEvenRow.s=0 at a
  change row5 preT preV preW preP preL preO secondOriginalEvenRow.t
    secondOriginalEvenRow.c secondOriginalEvenRow.s secondOriginalOddRow.r=0 at b
  rw [a,b,mul_zero,mul_zero,sub_zero,sub_zero]
  exact c

#print axioms preY
#print axioms preT
#print axioms preV
#print axioms preW
#print axioms preP
#print axioms preL
#print axioms preO
#print axioms residual_rows
end SecondWide

end
end MultiplicationBudget.BReflection.Semilinear
