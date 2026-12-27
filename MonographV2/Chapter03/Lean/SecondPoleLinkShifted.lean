import SecondPoleLinkLowSlots

/-! Separate all terms needed for low rows eight and nine in the original
commutative algebra. A common parameter t is extracted from both shifts. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

variable {R : Type} [CommRing R]

def cut (V p : R[X]) (j : ℕ) : R :=
  p.coeff j - p.coeff 8*V.coeff j

theorem cut_add (V p q : R[X]) (j : ℕ) :
    cut V (p+q) j=cut V p j+cut V q j := by
  simp only [cut,coeff_add]
  ring

theorem cut_sub (V p q : R[X]) (j : ℕ) :
    cut V (p-q) j=cut V p j-cut V q j := by
  simp only [cut,coeff_sub]
  ring

theorem cut_mul (V p : R[X]) (u : R) (j : ℕ) :
    cut V (C u*p) j=u*cut V p j := by
  simp only [cut,coeff_C_mul]
  ring

def shiftPair (s r : R) : R[X] := C s*X^2+C r*X

def auxQuot (V P : R[X]) (s r : R) : R[X] :=
  C (-(P.coeff 11))*X^3+C (-(s*P.coeff 11))*X-
    C (P.coeff 8-V.coeff 5*P.coeff 11+r*P.coeff 11)

def lowOne (T V W P : R[X]) (s r : R) :=
  0-(W+shiftPair s r)*P-T*auxQuot V P s r

def lowTwo (T V W P L : R[X]) (s r : R) :=
  let U := shiftPair s r
  0-W*L-C 2*(U*L)+U*U*V-(W+U)*auxQuot V P s r-C (s^2)*T

theorem shiftPair_bound (s r : R) : (shiftPair s r).natDegree ≤ 2 := by
  unfold shiftPair
  compute_degree!

theorem auxQuot_bound (V P : R[X]) (s r : R) : (auxQuot V P s r).natDegree ≤ 3 := by
  unfold auxQuot
  compute_degree!

variable [Nontrivial R]

theorem low_remainder_split {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hl : (lOf Y T).coeff 7=0) (h10 : (pOf Y T).coeff 10=0)
    (h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11)
    (t c s r : R) :
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let U := shiftPair s r
    let D := dFactor T W t c (t*s) (t*r)
    ∃ B : R[X], B.natDegree ≤ 4 ∧ B.coeff 3=c*t*P.coeff 11-4*t^3*s*r ∧
      Y%ₘD=Y%ₘT+C t*lowOne T V W P s r+C (t^2)*lowTwo T V W P L s r-
        C (t^3)*(W*W+C 3*(W*U))-C c*P-C (2*c*t)*L+C (2*c*t)*(U*V)+C (c^2)*V+B := by
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let U := shiftPair s r
  let D := dFactor T W t c (t*s) (t*r)
  let G := C t*U+C c
  let E := C t*W+G
  let B := 0-C (3*t^2*c)*W-C (2*t)*(G*G)-E*C ((t*s)^2)-C (c*t)*auxQuot V P s r
  have hW : Centered W 4 := w_top hy ht
  have hG : G.natDegree ≤ 2 := bound_add_same
    ((natDegree_C_mul_le ..).trans (shiftPair_bound _ _)) (by rw [natDegree_C];decide)
  have hE : E.natDegree ≤ 4 := bound_add_same ((natDegree_C_mul_le ..).trans hW.degree.le) (by omega)
  have hB : B.natDegree ≤ 4 := by
    have h₁ : (C (3*t^2*c)*W).natDegree ≤ 4 := (natDegree_C_mul_le ..).trans hW.degree.le
    have h₂ : (C (2*t)*(G*G)).natDegree ≤ 4 :=
      (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans (by omega))
    have h₃ : (E*C ((t*s)^2)).natDegree ≤ 4 := (natDegree_mul_C_le ..).trans hE
    have h₄ : (C (c*t)*auxQuot V P s r).natDegree ≤ 4 :=
      (natDegree_C_mul_le ..).trans ((auxQuot_bound ..).trans (by decide))
    exact bound_sub_same (bound_sub_same (bound_sub_same
      (bound_sub_same (by rw [natDegree_zero];decide) h₁) h₂) h₃) h₄
  have hh := (three_low_slots hy ht hl h10 h9 t c (t*s) (t*r)).2.2.2
  have hs : small c (t*s) (t*r)=G := by
    unfold G U shiftPair small
    rw [map_mul,map_mul]
    ring
  have hd : D=T+E := by
    change T+C t*W+C (t*s)*X^2+C (t*r)*X+C c=T+(C t*W+G)
    rw [←hs]
    unfold small
    ring
  have haux : C (-(t*P.coeff 11))*X^3+C (-(t*s*P.coeff 11))*X+
      C ((t*s)^2-t*(P.coeff 8-V.coeff 5*P.coeff 11)-t*r*P.coeff 11) =
      C t*auxQuot V P s r+C ((t*s)^2) := by
    unfold auxQuot
    simp only [map_neg,map_mul,map_sub,map_add]
    ring
  change Y%ₘD=Y%ₘT-(C t*W+small c (t*s) (t*r))*P-
    (C (t^2)*W+C (2*t)*small c (t*s) (t*r))*(C t*W+small c (t*s) (t*r)+L)+
    small c (t*s) (t*r)*small c (t*s) (t*r)*V-
    D*(C (-(t*P.coeff 11))*X^3+C (-(t*s*P.coeff 11))*X+
      C ((t*s)^2-t*(P.coeff 8-V.coeff 5*P.coeff 11)-t*r*P.coeff 11)) at hh
  rw [hs,haux] at hh
  have hB3 : B.coeff 3=c*t*P.coeff 11-4*t^3*s*r := by
    have h1 : G.coeff 1=t*r := by
      unfold G U shiftPair
      norm_num [coeff_C_mul,coeff_X_pow,coeff_C]
    have h2 : G.coeff 2=t*s := by
      unfold G U shiftPair
      norm_num [coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
    have hgg : (G*G).coeff 3=2*t^2*s*r := by
      have k := coeff_mul_next_bound hG hG (by decide) (by decide)
      change (G*G).coeff 3=G.coeff 2*G.coeff 1+G.coeff 1*G.coeff 2 at k
      rw [k,h1,h2]
      ring
    have h3 : E.coeff 3=0 := by
      unfold E
      rw [coeff_add,coeff_C_mul,hW.prev (by decide),
        coeff_eq_zero_above hG (by decide : 2<3),mul_zero,zero_add]
    have hq3 : (auxQuot V P s r).coeff 3= -(P.coeff 11) := by
      unfold auxQuot
      norm_num [coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
    unfold B
    rw [coeff_sub,coeff_sub,coeff_sub,coeff_sub,coeff_zero,coeff_C_mul,coeff_C_mul,
      coeff_mul_C,coeff_C_mul,hW.prev (by decide),hgg,h3,hq3]
    ring
  refine ⟨B,hB,hB3,?_⟩
  change Y%ₘD=Y%ₘT+C t*lowOne T V W P s r+C (t^2)*lowTwo T V W P L s r-
    C (t^3)*(W*W+C 3*(W*U))-C c*P-C (2*c*t)*L+C (2*c*t)*(U*V)+C (c^2)*V+B
  rw [hh,hd]
  unfold B E G lowOne lowTwo U
  simp only [map_pow,map_mul,map_ofNat]
  ring


omit [Nontrivial R] in
theorem cut_shifted_square {V W : R[X]} (hW : Centered W 4)
    (s r : R) (j : ℕ) (hj : j=5 ∨ j=6) :
    cut V (W*W+C 3*(W*shiftPair s r)) j =
      2*W.coeff (j-4)+3*(shiftPair s r).coeff (j-4)-V.coeff j := by
  let U := shiftPair s r
  have hU : U.natDegree ≤ 2 := shiftPair_bound s r
  have hWU : (W*U).natDegree ≤ 6 := natDegree_mul_le.trans (by rw [hW.degree];omega)
  have hWW : (W*W).coeff 8=1 := (hW.mul hW).top
  have hcut : (W*W+C 3*(W*U)).coeff 8=1 := by
    rw [coeff_add,hWW,coeff_C_mul,coeff_eq_zero_above hWU (by decide : 6<8),mul_zero,add_zero]
  have hw3 : W.coeff 3=0 := hW.prev (by decide)
  have a : (W*U).coeff j=U.coeff (j-4) := by
    rcases hj with rfl|rfl
    · have h := coeff_mul_next_bound hW.degree.le hU (by decide) (by decide)
      rw [hW.top,hw3,one_mul,zero_mul,add_zero] at h
      exact h
    have h := high_coeff_mul hW.degree.le hU
    rw [hW.top,one_mul] at h
    exact h
  have b : (W*W).coeff j=2*W.coeff (j-4) := by
    rcases hj with rfl|rfl
    · have h := coeff_mul_top_three hW.degree.le hW.degree.le (by decide) (by decide)
      change (W*W).coeff 5=W.coeff 4*W.coeff 1+W.coeff 3*W.coeff 2+
        W.coeff 2*W.coeff 3+W.coeff 1*W.coeff 4 at h
      change (W*W).coeff 5=2*W.coeff 1
      rw [h,hW.top,hw3]
      ring
    have h := coeff_mul_top_two hW.degree.le hW.degree.le (by decide) (by decide)
    change (W*W).coeff 6=W.coeff 4*W.coeff 2+W.coeff 3*W.coeff 3+W.coeff 2*W.coeff 4 at h
    change (W*W).coeff 6=2*W.coeff 2
    rw [h,hW.top,hw3]
    ring
  change cut V (W*W+C 3*(W*U)) j=2*W.coeff (j-4)+3*U.coeff (j-4)-V.coeff j
  rw [cut,hcut,coeff_add,coeff_C_mul,a,b,one_mul]

theorem low_pair_cut {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hl : (lOf Y T).coeff 7=0) (h10 : (pOf Y T).coeff 10=0)
    (h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11)
    (t c s r : R) (j : ℕ) (hj : j=5 ∨ j=6) :
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let U := shiftPair s r
    let D := dFactor T W t c (t*s) (t*r)
    cut V (Y%ₘD) j = cut V (Y%ₘT) j+t*cut V (lowOne T V W P s r) j+
      t^2*cut V (lowTwo T V W P L s r) j-
      t^3*(2*W.coeff (j-4)+3*U.coeff (j-4)-V.coeff j)-c*cut V P j-
      2*c*t*L.coeff j+2*c*t*cut V (U*V) j := by
  let V := vOf Y T
  let L := lOf Y T
  have hV : Centered V 8 := v_top hy ht
  have hW := w_top hy ht
  obtain ⟨B,hB,_,h⟩ := low_remainder_split hy ht hl h10 h9 t c s r
  have hZ : cut V B j=0 := by
    rw [cut,coeff_eq_zero_above hB (by omega : 4<j),
      coeff_eq_zero_above hB (by decide : 4<8),zero_mul,sub_zero]
  have hL : cut V L j=L.coeff j := by
    have h8 : L.coeff 8=0 := coeff_eq_zero_of_natDegree_lt (l_bound hy ht)
    rw [cut,h8,zero_mul,sub_zero]
  have hh : cut V V j=0 := by rw [cut,hV.top,one_mul,sub_self]
  dsimp only
  rw [h]
  have hsq := cut_shifted_square (V:=V) hW s r j hj
  rw [cut_add,cut_mul] at hsq
  simp only [cut_add,cut_sub,cut_mul]
  rw [hsq,hL,hh,hZ,mul_zero,add_zero,add_zero]

#print axioms cut_shifted_square
#print axioms low_pair_cut
#print axioms cut
#print axioms cut_add
#print axioms cut_sub
#print axioms cut_mul
#print axioms shiftPair
#print axioms auxQuot
#print axioms lowOne
#print axioms lowTwo
#print axioms low_remainder_split
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

/-! The mixed low equations before taking any valuation limit. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

variable {R : Type} [CommRing R] [Nontrivial R]

omit [Nontrivial R] in
theorem low_two_seven {T V W P L : R[X]} (hw : Centered W 4)
    (hl : L.natDegree ≤ 6) (s r : R) :
    (lowTwo T V W P L s r).coeff 7=
      -L.coeff 3-W.coeff 1*L.coeff 6-W.coeff 2*L.coeff 5-2*(s*L.coeff 5+r*L.coeff 6)+
      s^2*(V.coeff 3-T.coeff 7)+2*s*r*V.coeff 4+r^2*V.coeff 5+P.coeff 11 := by
  let U := shiftPair s r
  have hu : U.natDegree ≤ 2 := shiftPair_bound _ _
  have u1 : U.coeff 1=r := by unfold U shiftPair;norm_num [coeff_C_mul,coeff_X_pow]
  have u2 : U.coeff 2=s := by unfold U shiftPair;norm_num [coeff_C_mul,coeff_X_pow,coeff_X]
  have hWL : (W*L).coeff 7=L.coeff 3+W.coeff 2*L.coeff 5+W.coeff 1*L.coeff 6 := by
    have h := coeff_mul_top_three hw.degree.le hl (by decide) (by decide)
    rw [hw.top,hw.prev (by decide),one_mul,zero_mul,add_zero] at h
    exact h
  have hUL : (U*L).coeff 7=s*L.coeff 5+r*L.coeff 6 := by
    have h := coeff_mul_next_bound hu hl (by decide) (by decide)
    rw [u2,u1] at h
    exact h
  have hUV : (U*U*V).coeff 7=s^2*V.coeff 3+2*s*r*V.coeff 4+r^2*V.coeff 5 := by
    have h : U*U*V=C (s^2)*X^4*V+C (2*s*r)*X^3*V+C (r^2)*X^2*V := by
      unfold U shiftPair
      simp only [map_mul,map_pow,map_ofNat]
      ring
    rw [h]
    simp only [mul_assoc,coeff_add,coeff_C_mul]
    rw [show (7:ℕ)=4+3 by decide,coeff_X_pow_mul]
    change s^2*V.coeff 3+2*(s*(r*(X^3*V).coeff (3+4)))+r^2*(X^2*V).coeff (2+5)=_
    rw [coeff_X_pow_mul,coeff_X_pow_mul]
  have haux : ((W+U)*auxQuot V P s r).coeff 7= -(P.coeff 11) := by
    have h := high_coeff_mul (bound_add_same hw.degree.le (show U.natDegree≤4 by omega))
      (auxQuot_bound V P s r)
    have h3 : (auxQuot V P s r).coeff 3= -(P.coeff 11) := by
      unfold auxQuot
      norm_num [coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
    rw [coeff_add,hw.top,coeff_eq_zero_above hu (by decide : 2<4),add_zero,one_mul,h3] at h
    exact h
  change (0-W*L-C 2*(U*L)+U*U*V-(W+U)*auxQuot V P s r-C (s^2)*T).coeff 7=_
  simp only [coeff_sub,coeff_add,coeff_zero,coeff_C_mul,hWL,hUL,hUV,haux]
  ring

theorem low_mixed_seven {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hl : (lOf Y T).coeff 7=0) (h10 : (pOf Y T).coeff 10=0)
    (h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11)
    (t c s r : R) :
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let D := dFactor T W t c (t*s) (t*r)
    (Y%ₘD).coeff 7=(Y%ₘT).coeff 7+t*(lowOne T V W P s r).coeff 7+
      t^2*(-L.coeff 3-W.coeff 1*L.coeff 6-W.coeff 2*L.coeff 5-2*(s*L.coeff 5+r*L.coeff 6)+
        s^2*(V.coeff 3-T.coeff 7)+2*s*r*V.coeff 4+r^2*V.coeff 5+P.coeff 11)-
      c*P.coeff 7+2*c*t*(s*V.coeff 5+r*V.coeff 6) := by
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let U := shiftPair s r
  have hv : Centered V 8 := v_top hy ht
  have hw : Centered W 4 := w_top hy ht
  have hL : L.natDegree ≤ 6 :=
    degree_drop_of_coeff (show L.natDegree ≤ 7 from Nat.le_of_lt_succ (l_bound hy ht)) hl (by decide)
  obtain ⟨B,hB,_,h⟩ := low_remainder_split hy ht hl h10 h9 t c s r
  have huv : (U*V).coeff 7=s*V.coeff 5+r*V.coeff 6 := by
    unfold U shiftPair
    rw [add_mul,mul_assoc,mul_assoc,coeff_add,coeff_C_mul,coeff_C_mul,
      show (7:ℕ)=2+5 by decide,coeff_X_pow_mul]
    change s*V.coeff 5+r*(X*V).coeff 7=_
    rw [coeff_X_mul]
  have hwu : (W*U).coeff 7=0 := by
    have hu : U.natDegree ≤ 2 := shiftPair_bound _ _
    exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by rw [hw.degree];omega))
  have hww : (W*W).coeff 7=0 := (hw.mul hw).prev (by decide)
  dsimp only
  rw [h]
  simp only [coeff_add,coeff_sub,coeff_C_mul]
  rw [low_two_seven (T:=T) (V:=V) (P:=P) hw hL s r,
    hwu,hww,huv,hl,hv.prev (by decide),coeff_eq_zero_above hB (by decide : 4<7)]
  ring

#print axioms low_two_seven
#print axioms low_mixed_seven
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

/-! The mixed third coefficient, including the cubic quotient correction.
The last two summands retain both ct and the triple displacement. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 2300000

variable {R : Type} [CommRing R] [Nontrivial R]

theorem low_mixed_three {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hl : (lOf Y T).coeff 7=0) (h10 : (pOf Y T).coeff 10=0)
    (h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11)
    (t c s r : R) :
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let D := dFactor T W t c (t*s) (t*r)
    cut V (Y%ₘD) 3 = cut V (Y%ₘT) 3+t*cut V (lowOne T V W P s r) 3+
      t^2*cut V (lowTwo T V W P L s r) 3-
      t^3*(2*W.coeff 1*W.coeff 2+3*(W.coeff 1*s+W.coeff 2*r)-V.coeff 3)-
      c*cut V P 3-2*c*t*L.coeff 3+
      2*c*t*(s*(V.coeff 1-V.coeff 6*V.coeff 3)+r*V.coeff 2)+
      (c*t*P.coeff 11-4*t^3*s*r) := by
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let U := shiftPair s r
  have hv : Centered V 8 := v_top hy ht
  have hw : Centered W 4 := w_top hy ht
  have hu : U.natDegree ≤ 2 := shiftPair_bound _ _
  have h1 : U.coeff 1=r := by unfold U shiftPair;norm_num [coeff_C_mul,coeff_X_pow]
  have h2 : U.coeff 2=s := by unfold U shiftPair;norm_num [coeff_C_mul,coeff_X_pow,coeff_X]
  have h0 : U.coeff 0=0 := by unfold U shiftPair;norm_num [coeff_C_mul,coeff_X_pow]
  have h3 : U.coeff 3=0 := coeff_eq_zero_above hu (by decide)
  have hw3 : W.coeff 3=0 := hw.prev (by decide)
  have hw8 : (W*W).coeff 8=1 := (hw.mul hw).top
  have hwu8 : (W*U).coeff 8=0 :=
    coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by rw [hw.degree];omega))
  have hww : (W*W).coeff 3=2*W.coeff 1*W.coeff 2 := by
    rw [coeff_mul,show Finset.antidiagonal 3={(0,3),(1,2),(2,1),(3,0)} by decide +kernel]
    norm_num [Finset.sum_insert,hw3]
    ring
  have hwu : (W*U).coeff 3=W.coeff 1*s+W.coeff 2*r := by
    rw [coeff_mul,show Finset.antidiagonal 3={(0,3),(1,2),(2,1),(3,0)} by decide +kernel]
    norm_num [Finset.sum_insert,h0,h1,h2,h3]
  have huv : cut V (U*V) 3=s*(V.coeff 1-V.coeff 6*V.coeff 3)+r*V.coeff 2 := by
    unfold cut U shiftPair
    rw [add_mul,mul_assoc,mul_assoc,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,
      coeff_C_mul,coeff_C_mul]
    have h3' : (X^2*V).coeff 3=V.coeff 1 := by
      rw [show (3:ℕ)=2+1 by decide,coeff_X_pow_mul]
    have h8' : (X^2*V).coeff 8=V.coeff 6 := by
      rw [show (8:ℕ)=2+6 by decide,coeff_X_pow_mul]
    rw [h3',h8',coeff_X_mul,coeff_X_mul,hv.prev (by decide)]
    ring
  have hsq : cut V (W*W+C 3*(W*U)) 3=
      2*W.coeff 1*W.coeff 2+3*(W.coeff 1*s+W.coeff 2*r)-V.coeff 3 := by
    simp only [cut,coeff_add,coeff_C_mul,hww,hwu,hw8,hwu8]
    ring
  have hL : cut V L 3=L.coeff 3 := by
    have h8 : L.coeff 8=0 := coeff_eq_zero_of_natDegree_lt (l_bound hy ht)
    rw [cut,h8,zero_mul,sub_zero]
  have hh : cut V V 3=0 := by rw [cut,hv.top,one_mul,sub_self]
  obtain ⟨B,hB,h3B,h⟩ := low_remainder_split hy ht hl h10 h9 t c s r
  have htail : cut V B 3=c*t*P.coeff 11-4*t^3*s*r := by
    rw [cut,coeff_eq_zero_above hB (by decide : 4<8),zero_mul,sub_zero]
    exact h3B
  dsimp only
  rw [h]
  rw [cut_add,cut_mul] at hsq
  simp only [cut_add,cut_sub,cut_mul]
  rw [hsq,huv,hL,hh,htail,mul_zero,add_zero]

#print axioms low_mixed_three
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
