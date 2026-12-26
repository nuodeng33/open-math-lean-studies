import BRowInputGauge
open Polynomial
namespace MultiplicationBudget.BRowBridge
open OrderedB
noncomputable section
variable {R : Type} [CommRing R] [Nontrivial R]
set_option maxHeartbeats 1200000

def small (c s r:R) : R[X] := C s*X^2+C r*X+C c
omit [Nontrivial R] in
lemma small_bound (c s r:R) : (small c s r).natDegree≤2 := by
  unfold small;compute_degree!
omit [Nontrivial R] in
lemma small_coeff2 (c s r:R) : (small c s r).coeff 2=s := by simp [small,coeff_C_mul,coeff_X_pow]
omit [Nontrivial R] in
lemma small_coeff1 (c s r:R) : (small c s r).coeff 1=r := by simp [small,coeff_C_mul,coeff_X_pow]

/-- Shift a twelfth section by tW plus a quadratic. The high remainder
slots change by exactly the two retained free readout coordinates. -/
theorem gauge_shift {Y T : R[X]} (hy:Centered Y 32) (ht:Centered T 12)
    (hL7:(lOf Y T).coeff 7=0) (t c s r:R) :
    let V:=vOf Y T
    let W:=wOf Y T
    let D:=dFactor T W t c s r
    vOf Y D=V-C (2*t) ∧ wOf Y D=W ∧
      (lOf Y D).coeff 6=(lOf Y T).coeff 6 ∧ (lOf Y D).coeff 5=(lOf Y T).coeff 5 ∧
      (pOf Y D).coeff 11=(pOf Y T).coeff 11 ∧
      (pOf Y D).coeff 10=(pOf Y T).coeff 10-2*s ∧
      (pOf Y D).coeff 9=(pOf Y T).coeff 9-2*r := by
  dsimp only
  let V:=vOf Y T
  let W:=wOf Y T
  let L:=lOf Y T
  let P:=pOf Y T
  let D:=dFactor T W t c s r
  let E:=D-T
  let B:=small c s r
  have hv:=v_top hy ht
  have hw:=w_top hy ht
  have hd:=dFactor_center ht hw t c s r
  have hE:=dFactor_delta_bound (T:=T) hw t c s r
  change E.natDegree≤4 at hE
  have hEeq : E=C t*W+B := by unfold E D dFactor B small;ring
  have hE4 : E.coeff 4=t := by
    rw [hEeq,coeff_add,coeff_C_mul,hw.top,coeff_eq_zero_above (small_bound c s r) (by decide)]
    ring
  have hDT : T+E=D := by unfold E;ring
  have hVd : vOf Y D=V-C (2*t) := by
    have hdeg := v_diff_bound (k:=4) hy ht hE (by decide)
    rw [hDT] at hdeg
    have hcoeff := v_diff_coeff (k:=4) hy ht hE (by decide) (by decide)
    rw [hDT,hE4] at hcoeff
    have H : vOf Y D-V=C (-(2*t)) := by
      ext j
      by_cases hj:j=0
      · subst j;rw [coeff_sub,coeff_C_zero];linear_combination hcoeff
      · rw [coeff_eq_zero_above hdeg (by omega),coeff_C,ite_eq_right hj]
    rw [map_neg] at H
    linear_combination H
  have hWd : wOf Y D=W := by
    have hh := w_diff_eq (k:=4) hy ht hE (by decide)
    rw [hDT] at hh;exact hh
  have hLdiff := l_diff_bound (k:=4) hy ht hE (by decide)
  rw [hDT] at hLdiff
  have hL6 : L.natDegree≤6 := degree_drop_of_coeff (Nat.le_of_lt_succ (l_bound hy ht)) hL7 (by decide)
  have hP := p_bound (Y:=Y) ht
  change P.natDegree<12 at hP
  have hYrem := rem_bound (p:=Y) ht.monic ht.degree (by decide : 0<12)
  have hTL : T=V*W+L := by
    have H := (modByMonic_add_div T V).symm
    change T=L+V*W at H
    rw [H,add_comm]
  let Z:=E*E*V-E*P+Y%ₘT
  have hZ : Z.natDegree≤16 := by
    have h1 : (E*E*V).natDegree≤16 := natDegree_mul_le.trans (by have hEE : (E*E).natDegree≤8 := natDegree_mul_le.trans (by omega);rw [hv.degree];omega)
    have h2 : (E*P).natDegree≤16 := natDegree_mul_le.trans (by omega)
    exact bound_add_same (bound_sub_same h1 h2) (by omega)
  let Q:=P-C 2*(E*V-C t*D)
  have hZeq : Y=D*(D*(V-C (2*t))+Q)+Z := by
    have hh:=v_decompose Y T
    calc
      Y=Y%ₘT+T*P+T*T*V := hh.symm
      _=_ := by unfold Q Z;rw [←hDT];simp only [map_mul,map_ofNat];ring
  have hQdiv : Y /ₘ D = D*(V-C (2*t))+Q+Z /ₘ D := by
    have hh:=congrArg (fun p:R[X]=>p /ₘ D) hZeq
    rwa [add_divByMonic,mul_divByMonic_cancel_left _ hd.monic] at hh
  have hP_decompose : Y /ₘ D = pOf Y D+D*vOf Y D := (modByMonic_add_div _ _).symm
  have hPd : pOf Y D=Q+Z/ₘ D := by
    rw [hQdiv,hVd] at hP_decompose
    linear_combination -hP_decompose
  have hEV : E*V-C t*D=B*V-C t*(L+E) := by
    calc
      _ = C t*(W*V-D)+B*V := by nth_rw 1 [hEeq]; ring
      _ = B*V-C t*(L+E) := by
        have h1 : W*V-D=-(L+E) := by rw [←hDT];nth_rw 1 [hTL];ring
        rw [h1];ring
  have hPd' : pOf Y D - (P-C 2*(B*V)) = C 2*C t*(L+E)+Z/ₘ D := by
    rw [hPd]
    dsimp only [Q]
    rw [hEV]
    ring
  have hLE : (L+E).natDegree≤6 := bound_add_same hL6 (hE.trans (by decide))
  have hZdiv : (Z/ₘD).natDegree≤4 := by rw [natDegree_divByMonic _ hd.monic,hd.degree];omega
  have hlow : (pOf Y D-(P-C 2*(B*V))).natDegree≤6 := by
    rw [hPd',mul_assoc]
    have hA : (C t*(L+E)).natDegree≤6 := (natDegree_C_mul_le t (L+E)).trans hLE
    have hA' : (C (2:R)*(C t*(L+E))).natDegree≤6 := (natDegree_C_mul_le (2:R) (C t*(L+E))).trans hA
    exact bound_add_same hA' (hZdiv.trans (by decide))
  have hlow' (j:ℕ) (hj:6<j) : (pOf Y D).coeff j=P.coeff j-2*(B*V).coeff j := by
    have h:=coeff_eq_zero_above hlow hj
    rw [coeff_sub,sub_eq_zero,coeff_sub,coeff_C_mul] at h
    exact h
  have hB : B.natDegree≤2 := small_bound c s r
  have hBV11 : (B*V).coeff 11=0 :=
    coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by change B.natDegree+(vOf Y T).natDegree<11;rw [hv.degree];omega))
  have hBV10 : (B*V).coeff 10=s := by
    rw [show (10:ℕ)=2+8 by decide,high_coeff_mul (small_bound c s r) hv.degree.le,hv.top,small_coeff2,mul_one]
  have hBV9 : (B*V).coeff 9=r := by
    rw [show (9:ℕ)=2+8-1 by decide,coeff_mul_next_bound (small_bound c s r) hv.degree.le (by decide) (by decide),hv.top,hv.prev (by decide),small_coeff1]
    ring
  refine ⟨hVd,hWd,?_,?_,?_,?_,?_⟩
  · exact sub_eq_zero.mp (by simpa only [coeff_sub] using coeff_eq_zero_above hLdiff (by decide : 4<6))
  · exact sub_eq_zero.mp (by simpa only [coeff_sub] using coeff_eq_zero_above hLdiff (by decide : 4<5))
  · rw [hlow' _ (by decide),hBV11];ring
  · rw [hlow' _ (by decide),hBV10]
  · rw [hlow' _ (by decide),hBV9]

#print axioms gauge_shift
end
end MultiplicationBudget.BRowBridge
