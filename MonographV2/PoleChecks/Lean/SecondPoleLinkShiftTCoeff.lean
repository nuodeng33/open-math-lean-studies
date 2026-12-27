import SecondPoleLinkShiftRefined
import SecondPoleLinkDeepCut

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1950000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

/-- The t-pole only needs the leading fifth, sixth, and seventh
coefficients. Multiplying by t or s matches all three error bounds. -/
theorem disp_pole_end (t s f g n : K) (h2 : v 2=1) (h3 : v 3=1) (h7 : v 7=1)
    (ht : 1<v t) (hn : v n=1) (hs : v s*v f=v t^2)
    (e5 : v (t^3*n+2*s*t*n*f-s^2*g)<v t^3)
    (e6 : v (s*f+3*t^2)<v t^2)
    (e7 : v (t^2*n*f-2*s*t*g)<v t^2*v f) : False := by
  have hp := zero_lt_one.trans ht
  have h₅ : v (2*t*(t^3*n+2*s*t*n*f-s^2*g))<v t^4 := by
    rw [map_mul,map_mul,h2,one_mul,pow_succ' (v t) 3]
    exact mul_lt_mul_of_pos_left e5 hp
  have h₆ : v (3*n*t^2*(s*f+3*t^2))<v t^4 := by
    rw [map_mul,map_mul,map_mul,h3,hn,one_mul,one_mul,map_pow,
      show (4:ℕ)=2+2 from rfl,pow_add]
    exact mul_lt_mul_of_pos_left e6 (pow_pos hp 2)
  have h₇ : v (s*(t^2*n*f-2*s*t*g))<v t^4 := by
    rw [map_mul]
    have hsp := pos_of_mul_pos_left ((pow_pos hp 2).trans_eq hs.symm) zero_le
    refine (mul_lt_mul_of_pos_left e7 hsp).trans_eq ?_
    rw [mul_left_comm,hs,←pow_add]
  have h := v.map_sub_lt (v.map_sub_lt h₅ h₇) h₆
  rw [show 2*t*(t^3*n+2*s*t*n*f-s^2*g)-s*(t^2*n*f-2*s*t*g)-
      3*n*t^2*(s*f+3*t^2)= -7*n*t^4 by ring,map_mul,map_mul,v.map_neg,h7,hn,
    one_mul,one_mul,map_pow] at h
  exact h.false

theorem disp_pole_middle (t s f g n d w e : K) (h2 : v 2=1)
    (ht : 1<v t) (hs : v s*v f=v t^2)
    (hfs : v f≤1) (hw : v w<1) (hg : v s^2*v g≤v t^3)
    (hd : v d≤1) (he : v e<v f) :
    v ((-e+(n+w)*f+d*g)-n*f)<v f ∧
    v ((-2*e+2*(n+2*w)*f)-2*n*f)<v f := by
  have hp := zero_lt_one.trans ht
  have hsp := pos_of_mul_pos_left ((pow_pos hp 2).trans_eq hs.symm) zero_le
  have hfp := pos_of_mul_pos_right ((pow_pos hp 2).trans_eq hs.symm) zero_le
  have hg' : v g<v f := by
    apply (mul_lt_mul_iff_right₀ (pow_pos hsp 2)).mp
    refine hg.trans_lt ?_
    rw [pow_two,mul_assoc,hs,pow_succ' (v t) 2]
    have hsf : v t<v s := by
      have h' : v t<v t^2 := by rw [pow_two];exact lt_mul_of_one_lt_right hp ht
      exact h'.trans_le (hs.ge.trans (mul_le_of_le_one_right zero_le hfs))
    exact mul_lt_mul_of_pos_right hsf (pow_pos hp 2)
  have hW : v (w*f)<v f := by
    rw [map_mul];exact mul_lt_of_lt_one_left hfp hw
  have hG : v (d*g)<v f := by
    rw [map_mul];exact (mul_le_of_le_one_left zero_le hd).trans_lt hg'
  constructor
  · rw [show -e+(n+w)*f+d*g-n*f= -e+w*f+d*g by ring]
    exact v.map_add_lt (v.map_add_lt (by rwa [v.map_neg]) hW) hG
  rw [show -2*e+2*(n+2*w)*f-2*n*f=2*(2*(w*f)-e) by ring,map_mul,h2,one_mul]
  exact v.map_sub_lt (by rwa [map_mul,h2,one_mul]) he

#print axioms disp_pole_end
#print axioms disp_pole_middle
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1950000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)


theorem disp_pole_five (t c s r f g n O L D Cc U V Xs Xr Z : K)
    (h2 : v 2=1) (h3 : v 3=1) (ht : 1<v t) (hsf : v s*v f=v t^2)
    (hc : v c≤v t^2) (hsr : v s*v r≤v t*v f) (hf : v f≤1)
    (hr : v r≤1) (hg : v g<1)
    (ho : v O≤1) (hl : v L≤1) (hd : v D≤1) (he : v Cc≤1)
    (hu : v U≤v f) (hv : v V≤1) (hx : v (Xs-2*n*f)<v f) (hy : v Xr≤1) (hz : v Z≤1)
    (h : 0=O+t*L+t^2*D+t^3*n+c*Cc-2*c*t*g+s*(U+t*Xs)+r*(V+t*Xr)+s*r*Z-s^2*g-3*t^2*r) :
    v (t^3*n+2*s*t*n*f-s^2*g)<v t^3 := by
  have hp := zero_lt_one.trans ht
  have hsp := pos_of_mul_pos_left ((pow_pos hp 2).trans_eq hsf.symm) zero_le
  have h₂ : v t<v t^2 := by rw [pow_two];exact lt_mul_of_one_lt_right hp ht
  have h₃ : v t^2<v t^3 := by
    rw [pow_succ (v t) 2]
    exact lt_mul_of_one_lt_right (pow_pos hp 2) ht
  have h₁ := h₂.trans h₃
  have small {x y : K} (hx : v x<v t^3) (hy : v y≤1) : v (x*y)<v t^3 := by
    rw [map_mul];exact (mul_le_of_le_one_right zero_le hy).trans_lt hx
  have hct : v (2*c*t*g)<v t^3 := by
    rw [map_mul,map_mul,map_mul,h2,one_mul]
    have hh : v c*v t≤v t^3 := by
      rw [pow_succ (v t) 2]
      exact mul_le_mul_of_nonneg_right hc zero_le
    exact (mul_le_mul_of_nonneg_right hh zero_le).trans_lt
      (mul_lt_of_lt_one_right (pow_pos hp 3) hg)
  have hsu : v (s*U)<v t^3 := by
    rw [map_mul];exact (mul_le_mul_of_nonneg_left hu zero_le).trans_lt (hsf.trans_lt h₃)
  have hst : v (s*t*(Xs-2*n*f))<v t^3 := by
    rw [map_mul,map_mul]
    refine (mul_lt_mul_of_pos_left hx (mul_pos hsp hp)).trans_eq ?_
    rw [mul_comm (v s),mul_assoc,hsf,pow_succ' (v t) 2]
  have hr' : v (r*(V+t*Xr))<v t^3 := by
    rw [mul_comm]
    exact small (v.map_add_lt (hv.trans_lt (ht.trans h₁)) (small h₁ hy)) hr
  have hs'r : v (s*r)<v t^3 := by
    rw [map_mul];exact hsr.trans_lt ((mul_le_of_le_one_right zero_le hf).trans_lt h₁)
  have hA := v.map_add_lt (v.map_add_lt (v.map_add_lt (ho.trans_lt (ht.trans h₁))
    (small h₁ hl)) (small (x:=t^2) (by rwa [map_pow]) hd)) (small (hc.trans_lt h₃) he)
  rw [show t^3*n+2*s*t*n*f-s^2*g= -(O+t*L+t^2*D+c*Cc-2*c*t*g+
      s*U+s*t*(Xs-2*n*f)+r*(V+t*Xr)+s*r*Z-3*t^2*r) by linear_combination -h,v.map_neg]
  exact v.map_sub_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt
    (v.map_sub_lt hA hct) hsu) hst) hr') (small hs'r hz))
    (small (by rwa [map_mul,h3,one_mul,map_pow]) hr)

theorem disp_pole_seven (t c s r f g n O L D Cc U V Xr Z : K)
    (ht : 1<v t) (hsf : v s*v f=v t^2)
    (hc : v c≤v t^2) (hsr : v s*v r≤v t*v f) (hr : v r≤1)
    (ho : v O≤v f) (hl : v L≤v f) (hd : v (D-n*f)<v f) (he : v Cc<v f)
    (hu : v U<v f^2) (hv : v V≤v f) (hy : v Xr≤v f) (hz : v Z≤1)
    (h : 0=O+t*L+t^2*D+c*Cc+s*(U+t*(-2*g))+r*(V+t*Xr)+s*r*Z) :
    v (t^2*n*f-2*s*t*g)<v t^2*v f := by
  have hp := zero_lt_one.trans ht
  have hsp := pos_of_mul_pos_left ((pow_pos hp 2).trans_eq hsf.symm) zero_le
  have hfp := pos_of_mul_pos_right ((pow_pos hp 2).trans_eq hsf.symm) zero_le
  have ht₂ : v t<v t^2 := by rw [pow_two];exact lt_mul_of_one_lt_right hp ht
  have hh := mul_lt_mul_of_pos_right ht₂ hfp
  have h₁ := (lt_mul_of_one_lt_left hfp ht).trans hh
  have small {x y : K} (hx : v x<v t^2*v f) (hy : v y≤1) : v (x*y)<v t^2*v f := by
    rw [map_mul];exact (mul_le_of_le_one_right zero_le hy).trans_lt hx
  have first {x : K} (hx : v x≤v f) : v (t*x)<v t^2*v f := by
    rw [map_mul];exact (mul_le_mul_of_nonneg_left hx zero_le).trans_lt hh
  have hcc : v (c*Cc)<v t^2*v f := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right hc zero_le).trans_lt
      (mul_lt_mul_of_pos_left he (pow_pos hp 2))
  have hsu : v (s*U)<v t^2*v f := by
    rw [map_mul]
    refine (mul_lt_mul_of_pos_left hu hsp).trans_eq ?_
    rw [pow_two,←mul_assoc,hsf]
  have hr' : v (r*(V+t*Xr))<v t^2*v f := by
    rw [mul_comm];exact small (v.map_add_lt (hv.trans_lt h₁) (first hy)) hr
  have hs'r : v (s*r)<v t^2*v f := by rw [map_mul];exact hsr.trans_lt hh
  have ht' : v (t^2*(D-n*f))<v t^2*v f := by
    rw [map_mul,map_pow];exact mul_lt_mul_of_pos_left hd (pow_pos hp 2)
  rw [show t^2*n*f-2*s*t*g= -(O+t*L+t^2*(D-n*f)+c*Cc+s*U+r*(V+t*Xr)+s*r*Z)
      by linear_combination -h,v.map_neg]
  exact v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt
    (v.map_add_lt (ho.trans_lt h₁) (first hl)) ht') hcc) hsu) hr') (small hs'r hz)

#print axioms disp_pole_five
#print axioms disp_pole_seven
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.OrderedB MultiplicationBudget.BRowBridge
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 23000
variable {R : Type} [CommRing R] [Nontrivial R]

theorem disp_special_coeff {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hl : (lOf Y T).coeff 7=0) (h10 : (pOf Y T).coeff 10=0)
    (h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11) :
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let e := P.coeff 11
    let B := (shiftR0 (Y/ₘT) V).coeff 5
    let F := shiftForm T V W P L (Y%ₘT)
    let n := V.coeff 5-2*W.coeff 1
    let k := L.coeff 3-e
    (F 5).N=n ∧ (F 5).Xs= -2*k+2*V.coeff 5*L.coeff 6 ∧
    (F 7).D= -k+(n+W.coeff 1)*L.coeff 6+(V.coeff 6-W.coeff 2)*L.coeff 5 ∧
    (F 7).Cc=V.coeff 6*(V.coeff 6*e)-P.coeff 7 ∧
    (F 7).U+B=V.coeff 6*(P.coeff 7-e*T.coeff 8)+
      e*(T.coeff 6-V.coeff 2+V.coeff 5*V.coeff 5-V.coeff 5*T.coeff 9) ∧
    (F 7).Z=2*(V.coeff 4-V.coeff 6*V.coeff 6) := by
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let e := P.coeff 11
  let B := (shiftR0 (Y/ₘT) V).coeff 5
  let F := shiftForm T V W P L (Y%ₘT)
  have hv : Centered V 8 := v_top hy ht
  have hw : Centered W 4 := w_top hy ht
  have hv7 : V.coeff 7=0 := hv.prev (by decide)
  have hw3 : W.coeff 3=0 := hw.prev (by decide)
  have hw5 := coeff_eq_zero_above hw.degree.le (by decide : 4<5)
  have hw6 := coeff_eq_zero_above hw.degree.le (by decide : 4<6)
  have hw7 := coeff_eq_zero_above hw.degree.le (by decide : 4<7)
  have hl7 : L.coeff 7=0 := hl
  have hL : (W*L).coeff 7=L.coeff 3+W.coeff 1*L.coeff 6+W.coeff 2*L.coeff 5 := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ,hw.top,hw3,hw5,hw6,hw7,hl7]
    ring
  have hO : (W*shiftOrigin V P).coeff 7= -e := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ,hw.top,hw7,shiftOrigin,coeff_sub,coeff_C_mul,
      coeff_X_pow,coeff_C,e]
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · change cut V (shiftCross V W P L 1) 5= -2*(L.coeff 3-P.coeff 11)+2*V.coeff 5*L.coeff 6
    norm_num [cut,shiftCross,coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow_mul',shiftOrigin,
      coeff_X_pow,coeff_C,hw.top,hw7]
    ring
  · change cut V (shiftNext V W P L) 7+cut V (X^2*V) 7*L.coeff 6+cut V (X*V) 7*L.coeff 5=
      -(L.coeff 3-e)+(V.coeff 5-2*W.coeff 1+W.coeff 1)*L.coeff 6+
      (V.coeff 6-W.coeff 2)*L.coeff 5
    norm_num [cut,shiftNext,coeff_sub,coeff_X_pow_mul',coeff_X_mul,hv7,hL,hO]
    ring
  · change cut V (X*V) 7*(V.coeff 6*e)-cut V P 7=V.coeff 6*(V.coeff 6*e)-P.coeff 7
    norm_num [cut,coeff_X_mul,hv7]
  · have hh : P.coeff 5-P.coeff 8*V.coeff 5=B+e*(V.coeff 2-V.coeff 5*V.coeff 5) :=
      low_cut_intercept hy ht h10 h9 2
    have h' : (F 7).U=0-P.coeff 5+e*T.coeff 6+
        V.coeff 5*(P.coeff 8-T.coeff 9*e)+V.coeff 6*(P.coeff 7-e*T.coeff 8) :=
      (shift_seven_coeff (T:=T) (P:=P) (L:=L) (O:=Y%ₘT) hv hw).2.2
    change (F 7).U+B=V.coeff 6*(P.coeff 7-e*T.coeff 8)+
      e*(T.coeff 6-V.coeff 2+V.coeff 5*V.coeff 5-V.coeff 5*T.coeff 9)
    rw [h']
    linear_combination -hh
  change 2*(cut V (X^3*V) 7-cut V (X*V) 7*V.coeff 6)=2*(V.coeff 4-V.coeff 6*V.coeff 6)
  norm_num [cut,coeff_X_pow_mul',coeff_X_mul,hv7]

#print axioms disp_special_coeff
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
