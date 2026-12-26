import BRowHigh
open Polynomial
namespace MultiplicationBudget.BRowBridge
open OrderedB
noncomputable section
variable {R : Type} [CommRing R] [Nontrivial R]
set_option maxHeartbeats 1000000

lemma w_diff_eq {Y T E : R[X]} {k : ℕ} (hy : Centered Y 32) (ht : Centered T 12)
    (he : E.natDegree ≤ k) (hk : k≤7) : wOf Y (T+E) = wOf Y T := by
  have ht' := ht.add (q:=E) (by omega)
  have hv := v_top hy ht
  have hv' := v_top hy ht'
  have hw := w_top hy ht
  have hl := l_bound hy ht
  have hd := v_diff_bound hy ht he hk
  let V := vOf Y T
  let V' := vOf Y (T+E)
  let W := wOf Y T
  let L := lOf Y T
  let e := L+E-W*(V'-V)
  change (V'-V).natDegree≤k-4 at hd
  change L.natDegree<8 at hl
  have hprod : (W*(V'-V)).natDegree≤7 := natDegree_mul_le.trans (by change (wOf Y T).natDegree + (V'-V).natDegree ≤ 7; rw [hw.degree];omega)
  have hadd : (L+E).natDegree≤7 := by
    apply (natDegree_add_le L E).trans
    exact max_le (by omega) (by omega)
  have hdeg : e.natDegree≤7 := (natDegree_sub_le _ _).trans (max_le hadd hprod)
  have hdiv := modByMonic_add_div T V
  change L+V*W=T at hdiv
  have hEq : e + V'*W = T+E := by
    dsimp only [e]
    calc
     _ = (L+V*W)+E := by ring
     _ = _ := by rw [hdiv]
  exact (div_modByMonic_unique W e hv'.monic
    ⟨hEq,degree_lt_of_bound hdeg hv'.monic hv'.degree (by decide)⟩).1

lemma l_diff_formula {Y T E : R[X]} {k : ℕ} (hy : Centered Y 32) (ht : Centered T 12)
    (he : E.natDegree ≤ k) (hk : k≤7) :
    lOf Y (T+E) - lOf Y T = E - wOf Y T * (vOf Y (T+E)-vOf Y T) := by
  unfold lOf
  rw [modByMonic_eq_sub_mul_div,modByMonic_eq_sub_mul_div]
  change T+E-vOf Y (T+E)*wOf Y (T+E) - (T-vOf Y T*wOf Y T) = _
  rw [w_diff_eq hy ht he hk]
  ring

lemma l_diff_bound {Y T E : R[X]} {k : ℕ} (hy : Centered Y 32) (ht : Centered T 12)
    (he : E.natDegree ≤ k) (hk : k≤7) :
    (lOf Y (T+E)-lOf Y T).natDegree ≤ k := by
  rw [l_diff_formula hy ht he hk]
  by_cases hh : 4≤k
  · have hd := v_diff_bound hy ht he hk
    have hw := w_top hy ht
    have hprod : (wOf Y T*(vOf Y (T+E)-vOf Y T)).natDegree≤k := natDegree_mul_le.trans (by rw [hw.degree];omega)
    exact (natDegree_sub_le _ _).trans (max_le he hprod)
  · rw [v_diff_zero hy ht he (by omega),sub_self,mul_zero,sub_zero]
    exact he

lemma l_diff_coeff {Y T E : R[X]} {k : ℕ} (hy : Centered Y 32)
    (ht : Centered T 12) (he : E.natDegree ≤ k) (h4 : 4≤k) (hk : k≤7) :
    (lOf Y (T+E)).coeff k = (lOf Y T).coeff k + 3*E.coeff k := by
  have hD := v_diff_bound hy ht he hk
  have hW := w_top hy ht
  have hV := v_diff_coeff hy ht he h4 hk
  have heq := congrArg (fun z : R[X] => z.coeff k) (l_diff_formula hy ht he hk)
  rw [coeff_sub,coeff_sub,show k=4+(k-4) by omega] at heq
  rw [high_coeff_mul hW.degree.le hD,hW.top,one_mul,coeff_sub,show 4+(k-4)=k by omega] at heq
  linear_combination heq-hV

lemma p_diff_div {Y T E : R[X]} {k : ℕ} (hy : Centered Y 32) (ht : Centered T 12)
    (he : E.natDegree ≤ k) (hk : k<4) :
    pOf Y (T+E)-pOf Y T =
      (Y %ₘ T - ((T+E)*(T+E)-T*T)*vOf Y T - E*pOf Y T) /ₘ (T+E) := by
  have ht' := ht.add (q:=E) (by omega)
  have H := v_decompose Y T
  have H' : Y = (T+E)*((T+E)*vOf Y T+pOf Y T) +
      (Y %ₘ T - ((T+E)*(T+E)-T*T)*vOf Y T - E*pOf Y T) := by
    calc
      Y = Y %ₘ T + T*pOf Y T + T*T*vOf Y T := H.symm
      _ = _ := by ring
  have HH := congrArg (fun z : R[X] => z /ₘ (T+E)) H'
  rw [add_divByMonic,mul_divByMonic_cancel_left _ ht'.monic] at HH
  have Hdiv := modByMonic_add_div (Y /ₘ (T+E)) (T+E)
  change pOf Y (T+E) + (T+E)*vOf Y (T+E) = Y /ₘ (T+E) at Hdiv
  rw [v_diff_zero hy ht he hk,HH] at Hdiv
  linear_combination Hdiv

lemma p_diff_bound {Y T E : R[X]} {k : ℕ} (hy : Centered Y 32) (ht : Centered T 12)
    (he : E.natDegree ≤ k) (hk : k<4) :
    (pOf Y (T+E)-pOf Y T).natDegree ≤ 8+k := by
  have ht' := ht.add (q:=E) (by omega)
  have hv := v_top hy ht
  have hp := p_bound (Y:=Y) ht
  have hr := rem_bound (p:=Y) ht.monic ht.degree (by decide : 0<12)
  have hsq := square_diff_bound ht he (by omega)
  have hprod : (((T+E)*(T+E)-T*T)*vOf Y T).natDegree ≤ 20+k :=
    natDegree_mul_le.trans (by rw [hv.degree];omega)
  have hEP : (E*pOf Y T).natDegree ≤ 20+k := natDegree_mul_le.trans (by omega)
  have h : (Y %ₘ T - ((T+E)*(T+E)-T*T)*vOf Y T - E*pOf Y T).natDegree ≤ 20+k := by
    have h' := (natDegree_sub_le (Y %ₘ T) (((T+E)*(T+E)-T*T)*vOf Y T)).trans (max_le (show (Y%ₘT).natDegree≤20+k by omega) hprod)
    exact (natDegree_sub_le _ _).trans (max_le h' hEP)
  rw [p_diff_div hy ht he hk,natDegree_divByMonic _ ht'.monic,ht'.degree]
  omega

lemma p_diff_coeff {Y T E : R[X]} {k : ℕ} (hy : Centered Y 32) (ht : Centered T 12)
    (he : E.natDegree ≤ k) (hk : k<4) :
    (pOf Y (T+E)).coeff (8+k) = (pOf Y T).coeff (8+k) - 2*E.coeff k := by
  have ht' := ht.add (q:=E) (by omega)
  have hv := v_top hy ht
  have hp := p_bound (Y:=Y) ht
  have hr := rem_bound (p:=Y) ht.monic ht.degree (by decide : 0<12)
  have hsq := square_diff_bound ht he (by omega)
  have hEP : (E*pOf Y T).natDegree < 20+k := natDegree_mul_le.trans_lt (by omega)
  let p := Y %ₘ T - ((T+E)*(T+E)-T*T)*vOf Y T - E*pOf Y T
  have hdiv : pOf Y (T+E)-pOf Y T=p /ₘ (T+E) := p_diff_div hy ht he hk
  have hde := modByMonic_add_div p (T+E)
  rw [←hdiv] at hde
  have hrem := rem_bound (p:=p) ht'.monic ht'.degree (by decide : 0<12)
  have h := congrArg (fun z : R[X] => z.coeff (12+(8+k))) hde
  rw [coeff_add,coeff_eq_zero_of_natDegree_lt (by omega : (p %ₘ (T+E)).natDegree<12+(8+k)),zero_add,
    high_coeff_mul ht'.degree.le (p_diff_bound hy ht he hk),ht'.top,one_mul,coeff_sub] at h
  unfold p at h
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (by omega : (E*pOf Y T).natDegree<12+(8+k)),sub_zero,coeff_sub,
      coeff_eq_zero_of_natDegree_lt (by omega : (Y %ₘ T).natDegree<12+(8+k)),zero_sub,
      show 12+(8+k)=12+k+8 by omega,high_coeff_mul hsq hv.degree.le,hv.top,mul_one,
      square_diff_coeff ht he (by omega)] at h
  linear_combination h

#print axioms w_diff_eq
#print axioms l_diff_coeff
#print axioms p_diff_coeff
end
end MultiplicationBudget.BRowBridge
