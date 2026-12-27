import SecondPoleLinkShifted
import SecondPoleLinkCubicOriginal

/- Extend the scalar affine formulas of FirstPeakConstant and
FirstPeakSlopeThird to dual-number coefficients. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 14500

variable {K : Type} [CommRing K]

def sweep (V : K[X]) (i : ℕ) (P : K[X]) := P.coeff i-P.coeff 8*V.coeff i

theorem sweep_add (V : K[X]) (i : ℕ) (P Q : K[X]) :
    sweep V i (P+Q)=sweep V i P+sweep V i Q := cut_add V P Q i

theorem sweep_sub (V : K[X]) (i : ℕ) (P Q : K[X]) :
    sweep V i (P-Q)=sweep V i P-sweep V i Q := cut_sub V P Q i

theorem sweep_scale (V : K[X]) (i : ℕ) (c : K) (P : K[X]) :
    sweep V i (C c*P)=c*sweep V i P := cut_mul V P c i

theorem change_aux (O P D H L E V B J z u : K[X]) :
    O-(E+z)*P-(H+u*z)*(E+z+L)+(B+z)*(B+z)*V-(D+z)*J =
    O-E*P-H*(E+L)+B*B*V-D*J + z*(2*B*V-P-u*L)+z*(z*V)-
      z*(H+u*E+u*z+J) := by ring

def delta (V L P : K[X]) (t s r : K) :=
  2*small 0 s r*V-P-C (2*t)*L

def main (T V W L P O : K[X]) (t c s r : K) :=
  let B := small c s r
  let E := C t*W+B
  let D := dFactor T W t c s r
  let p := P.coeff 11
  O-E*P-(C (t^2)*W+C (2*t)*B)*(E+L)+B*B*V-
    D*(C (-(t*p))*X^3+C (-(s*p))*X+C (s^2-t*(P.coeff 8-V.coeff 5*p)-r*p))

theorem main_cut {T V W : K[X]} (L P O : K[X]) (t c s r : K) (i : ℕ) (hi : 4 < i)
    (hv : Centered V 8) (hw : Centered W 4) :
    sweep V i (main T V W L P O t c s r)=
      sweep V i (main T V W L P O t 0 s r)+c*sweep V i (delta V L P t s r) := by
  let B := small 0 s r
  let E := C t*W+B
  let D := dFactor T W t 0 s r
  let p := P.coeff 11
  let J := C (-(t*p))*X^3+C (-(s*p))*X+C (s^2-t*(P.coeff 8-V.coeff 5*p)-r*p)
  let H := C (t^2)*W+C (2*t)*B
  have eb : small c s r=B+C c := by simp [B,small]
  have ed : dFactor T W t c s r=D+C c := by simp [D,dFactor]
  have ee : C t*W+small c s r=E+C c := by rw [eb,←add_assoc]
  have eh : C (t^2)*W+C (2*t)*small c s r=H+C (2*t)*C c := by
    rw [eb,mul_add,←add_assoc]
  have eq : main T V W L P O t c s r=main T V W L P O t 0 s r +
      C c*delta V L P t s r+C c*(C c*V)-C c*(H+C (2*t)*E+C (2*t)*C c+J) := by
    dsimp only [main]
    rw [ee,eh,eb,ed]
    exact change_aux O P D H L E V B J (C c) (C (2*t))
  have low : (H+C (2*t)*E+C (2*t)*C c+J).natDegree≤4 := by
    have b : B.natDegree≤4 := (small_bound 0 s r).trans (by decide)
    have e : E.natDegree≤4 := bound_add_same ((natDegree_C_mul_le ..).trans hw.degree.le) b
    have l : H.natDegree≤4 := bound_add_same ((natDegree_C_mul_le ..).trans hw.degree.le)
      ((natDegree_C_mul_le ..).trans b)
    have j : J.natDegree≤4 := by unfold J;compute_degree!
    exact bound_add_same (bound_add_same (bound_add_same l ((natDegree_C_mul_le ..).trans e))
      ((natDegree_C_mul_le ..).trans (by simp))) j
  have cutlow {Q : K[X]} (b : Q.natDegree≤4) : sweep V i Q=0 := by
    rw [sweep,coeff_eq_zero_above b hi,coeff_eq_zero_above b (by decide : 4<8),
      zero_mul,sub_zero]
  have vv : sweep V i V=0 := by rw [sweep,hv.top,one_mul,sub_self]
  rw [eq,sweep_sub,sweep_add,sweep_add,sweep_scale,sweep_scale,sweep_scale,sweep_scale,vv,
    cutlow low,mul_zero,mul_zero,add_zero,sub_zero]

theorem delta_coeff (V L P : K[X]) (t s r : K) (i : ℕ) (hi : 2 ≤ i) :
    (delta V L P t s r).coeff i =
      2*(s*V.coeff (i-2)+r*V.coeff (i-1))-P.coeff i-2*t*L.coeff i := by
  have e : 2*small 0 s r*V=C 2*(C s*(X^2*V)+C r*(X^1*V)) := by
    rw [small,map_zero,map_ofNat,pow_one,add_zero]
    ring
  rw [delta,e,coeff_sub,coeff_sub,coeff_C_mul,coeff_add,coeff_C_mul,coeff_C_mul,
    coeff_C_mul,coeff_X_pow_mul',coeff_X_pow_mul',ite_eq_left hi,ite_eq_left (by omega : 1 ≤ i)]

theorem delta_cut {V L : K[X]} (P : K[X]) (t s r : K) (i : ℕ) (hi : 2 ≤ i)
    (hv : Centered V 8) (hl : L.natDegree≤6) :
    sweep V i (delta V L P t s r)=
      2*(s*V.coeff (i-2)+r*V.coeff (i-1))-P.coeff i-2*t*L.coeff i-
        (2*s*V.coeff 6-P.coeff 8)*V.coeff i := by
  rw [sweep,delta_coeff _ _ _ _ _ _ _ hi,delta_coeff _ _ _ _ _ _ 8 (by decide),
    hv.prev (by decide),coeff_eq_zero_above hl (by decide : 6<8)]
  ring

theorem main_cut_three {T V W : K[X]} (L P O : K[X]) (t c s r : K)
    (hv : Centered V 8) (hw : Centered W 4) :
    sweep V 3 (main T V W L P O t c s r)=
      sweep V 3 (main T V W L P O t 0 s r)+c*(sweep V 3 (delta V L P t s r)+t*P.coeff 11) := by
  let B := small 0 s r
  let E := C t*W+B
  let D := dFactor T W t 0 s r
  let p := P.coeff 11
  let J := C (-(t*p))*X^3+C (-(s*p))*X+C (s^2-t*(P.coeff 8-V.coeff 5*p)-r*p)
  let H := C (t^2)*W+C (2*t)*B
  have eb : small c s r=B+C c := by simp [B,small]
  have ed : dFactor T W t c s r=D+C c := by simp [D,dFactor]
  have ee : C t*W+small c s r=E+C c := by rw [eb,←add_assoc]
  have eh : C (t^2)*W+C (2*t)*small c s r=H+C (2*t)*C c := by
    rw [eb,mul_add,←add_assoc]
  have eq : main T V W L P O t c s r=main T V W L P O t 0 s r +
      C c*delta V L P t s r+C c*(C c*V)-C c*(H+C (2*t)*E+C (2*t)*C c+J) := by
    dsimp only [main]
    rw [ee,eh,eb,ed]
    exact change_aux O P D H L E V B J (C c) (C (2*t))
  have low : (H+C (2*t)*E+C (2*t)*C c+J).natDegree≤4 := by
    have b : B.natDegree≤4 := (small_bound 0 s r).trans (by decide)
    have e : E.natDegree≤4 := bound_add_same ((natDegree_C_mul_le ..).trans hw.degree.le) b
    have l : H.natDegree≤4 := bound_add_same ((natDegree_C_mul_le ..).trans hw.degree.le)
      ((natDegree_C_mul_le ..).trans b)
    have j : J.natDegree≤4 := by unfold J;compute_degree!
    exact bound_add_same (bound_add_same (bound_add_same l ((natDegree_C_mul_le ..).trans e))
      ((natDegree_C_mul_le ..).trans (by simp))) j
  have b : B.coeff 3=0 := coeff_eq_zero_above (small_bound 0 s r) (by decide)
  have low3 : sweep V 3 (H+C (2*t)*E+C (2*t)*C c+J)= -(t*p) := by
    rw [sweep,coeff_eq_zero_above low (by decide : 4<8),zero_mul,sub_zero]
    simp only [H,E,J,coeff_add,coeff_C_mul,b,coeff_C,coeff_X_pow,coeff_X]
    have w : W.coeff 3=0 := hw.prev (by decide)
    norm_num [w]
  have vv : sweep V 3 V=0 := by rw [sweep,hv.top,one_mul,sub_self]
  rw [eq,sweep_sub,sweep_add,sweep_add,sweep_scale,sweep_scale,sweep_scale,sweep_scale,vv,low3]
  unfold p
  ring

#print axioms sweep
#print axioms sweep_add
#print axioms sweep_sub
#print axioms sweep_scale
#print axioms change_aux
#print axioms main
#print axioms delta
#print axioms main_cut
#print axioms main_cut_three
#print axioms delta_coeff
#print axioms delta_cut
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite

/- Full rectangular section in the commutative ring. The high cubic
retains the contribution to degree three from both shifts. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 14500

variable {K : Type} [CommRing K]

def freeQuot (V P : K[X]) :=
  C (P.coeff 11)*X^3+C (P.coeff 8-P.coeff 11*V.coeff 5)

theorem residual_product (V P : K[X]) (i : ℕ) (hi : 3 ≤ i) :
    (freeQuot V P*V).coeff i = P.coeff 11*V.coeff (i-3) +
      (P.coeff 8-P.coeff 11*V.coeff 5)*V.coeff i := by
  rw [freeQuot,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow_mul',ite_eq_left hi]

variable [Nontrivial K]

theorem reciprocal_const {P V T Q : K[X]} (hV : Centered V 8)
    (hp : P.natDegree≤11) (hQ : P+T*V=Q)
    (h10 : P.coeff 10=0) (h9 : P.coeff 9=V.coeff 6*P.coeff 11) :
    shiftR0 Q V=P-freeQuot V P*V := by
  let B := P-freeQuot V P*V
  have q : (freeQuot V P).natDegree≤3 := by
    unfold freeQuot
    compute_degree!
  have b11 : B.natDegree≤11 :=
    bound_sub_same hp (natDegree_mul_le.trans (by rw [hV.degree];omega))
  have v7 : V.coeff 7=0 := hV.prev (by decide)
  have b10 : B.natDegree≤10 := by
    refine degree_drop_of_coeff b11 ?_ (by decide)
    rw [show B=P-freeQuot V P*V from rfl,coeff_sub,residual_product _ _ 11 (by decide),
      coeff_eq_zero_above hV.degree.le (by decide : 8<11)]
    rw [show V.coeff (11-3)=1 from hV.top]
    ring
  have b9 : B.natDegree≤9 := by
    refine degree_drop_of_coeff b10 ?_ (by decide)
    rw [show B=P-freeQuot V P*V from rfl,coeff_sub,residual_product _ _ 10 (by decide),
      coeff_eq_zero_above hV.degree.le (by decide : 8<10)]
    rw [h10,show V.coeff (10-3)=0 from v7]
    ring
  have b8 : B.natDegree≤8 := by
    refine degree_drop_of_coeff b9 ?_ (by decide)
    rw [show B=P-freeQuot V P*V from rfl,coeff_sub,residual_product _ _ 9 (by decide),
      coeff_eq_zero_above hV.degree.le (by decide : 8<9)]
    change P.coeff 9-(P.coeff 11*V.coeff 6+(P.coeff 8-P.coeff 11*V.coeff 5)*0)=0
    rw [h9]
    ring
  have b7 : B.natDegree≤7 := by
    refine degree_drop_of_coeff b8 ?_ (by decide)
    rw [show B=P-freeQuot V P*V from rfl,coeff_sub,residual_product _ _ 8 (by decide),
      hV.top]
    change P.coeff 8-(P.coeff 11*V.coeff 5+(P.coeff 8-P.coeff 11*V.coeff 5)*1)=0
    ring
  exact (div_modByMonic_unique (T+freeQuot V P) B hV.monic
    ⟨by rw [←hQ];unfold B;ring,degree_lt_of_bound b7 hV.monic hV.degree (by decide)⟩).2

theorem slot_R0 {Y T : K[X]} (hy : Centered Y 32) (hT : Centered T 12)
    (h10 : (pOf Y T).coeff 10=0)
    (h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11)
    (i : ℕ) (hi : 3 ≤ i) :
    let V := vOf Y T
    let P := pOf Y T
    (shiftR0 (Y/ₘT) V).coeff i =
      P.coeff i - (P.coeff 11*V.coeff (i-3) +
        (P.coeff 8-P.coeff 11*V.coeff 5)*V.coeff i) := by
  have h : pOf Y T+T*vOf Y T=Y/ₘT := modByMonic_add_div _ _
  dsimp only
  rw [reciprocal_const (v_top hy hT) (Nat.le_of_lt_succ (p_bound hT)) h h10 h9,
    coeff_sub,residual_product _ _ _ hi]

variable [Algebra ℚ K]

def shiftLin (s r : K) (U : K[X]) (j : ℕ) :=
  if j=6 then s else if j=5 then r else s*U.coeff 1+r*U.coeff 2

theorem cubic_shift {Y : K[X]} (hy : Centered Y 32) (w : RowInput K)
    (j : ℕ) (hj : j=6 ∨ j=5 ∨ j=3) :
    let T := sectionT Y w
    let V := vOf Y T
    let U := wbar V (wOf Y T)
    let P := pOf Y T
    let L := lOf Y T
    let z := {w with t:=0,c:=0,s:=0,r:=0,u:=0}
    (secS Y w).coeff j = (secS Y z).coeff j+
        (L.coeff j-(if j=3 then P.coeff 11 else 0))*w.u-
        w.x*shiftLin w.s w.r U j := by
  let z := {w with t:=0,c:=0,s:=0,r:=0,u:=0}
  have ok := sectionT_ok hy w
  have h := actual_second_corrected_shift hy w
  have he := SecondPole.erase_t hy w j (by omega)
  dsimp only
  rw [show (secS Y z).coeff j=_ from he.symm]
  rcases hj with rfl|rfl|rfl
  · rw [ok.L6,ite_eq_right (by decide),sub_zero,shiftLin,ite_eq_left rfl]
    exact h.1
  · rw [ok.L5,ite_eq_right (by decide),sub_zero,shiftLin,ite_eq_right (by decide),ite_eq_left rfl]
    exact h.2.1
  · rw [ok.P11,ite_eq_left rfl,shiftLin,ite_eq_right (by decide),ite_eq_right (by decide)]
    exact h.2.2.2

theorem cubic_row {Y : K[X]} (hy : Centered Y 32) (w : RowInput K) (zero : rows Y w=0)
    (j : ℕ) (hj : j=6 ∨ j=5 ∨ j=3) :
    let T := sectionT Y w
    let Q := Y/ₘT
    let V := vOf Y T
    let U := wbar V (wOf Y T)
    let P := pOf Y T
    let L := lOf Y T
    0=(shiftR0 Q V).coeff j+w.x*(shiftR1 Q V U).coeff j+
      w.x^2*(shiftR2 Q V U).coeff j+w.x^3*(shiftR3 Q V U).coeff j+
      (L.coeff j-(if j=3 then P.coeff 11 else 0))*w.u-w.x*shiftLin w.s w.r U j := by
  have hz : (secS Y w).coeff j=0 := by
    rcases hj with rfl|rfl|rfl
    · exact congrFun zero 1
    · exact congrFun zero 2
    · exact congrFun zero 3
  have hs := cubic_shift hy w j hj
  rw [hz] at hs
  let zeroRow := {w with t:=0,c:=0,s:=0,r:=0,u:=0}
  let T := sectionT Y w
  let Q := Y/ₘT
  let V := vOf Y T
  let U := wbar V (wOf Y T)
  have ht : Centered T 12 := section_center Y w
  have hQ : Centered Q 20 := div_centered hy ht (by decide) (by decide)
  have hv : Centered V 8 := v_top hy ht
  have hu : Centered U 4 := wbar_top _ _
  have hq : secQuot Y zeroRow=Q := by
    change Y/ₘ(T+C 0*wOf Y T+C 0*X^2+C 0*X+C 0)=Y/ₘT
    simp only [map_zero,zero_mul,add_zero]
  have hc : secC Y zeroRow=V-C w.x*U := by
    change V-(C w.x*U+C 0)=V-C w.x*U
    rw [map_zero,add_zero]
  dsimp only at hs
  rw [secS,hq,hc,variable_octic_high hQ.degree.le hv hu w.x j (by omega)] at hs
  exact hs

#print axioms freeQuot
#print axioms residual_product
#print axioms reciprocal_const
#print axioms slot_R0
#print axioms shiftLin
#print axioms cubic_shift
#print axioms cubic_row
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite
