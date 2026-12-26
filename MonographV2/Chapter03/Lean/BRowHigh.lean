import BRowDivision
open Polynomial
namespace MultiplicationBudget.BRowBridge
open OrderedB
noncomputable section
variable {R : Type} [CommRing R] [Nontrivial R]
set_option maxHeartbeats 1000000

def vOf (Y T : R[X]) := Y /ₘ T /ₘ T
def pOf (Y T : R[X]) := (Y /ₘ T) %ₘ T
def wOf (Y T : R[X]) := T /ₘ vOf Y T
def lOf (Y T : R[X]) := T %ₘ vOf Y T

lemma v_top {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12) :
    Centered (vOf Y T) 8 := by
  exact div_centered (div_centered hy ht (by decide) (by decide)) ht (by decide) (by decide)

lemma w_top {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12) :
    Centered (wOf Y T) 4 := by
  exact div_centered ht (v_top hy ht) (by decide) (by decide)

lemma p_bound {Y T : R[X]} (ht : Centered T 12) : (pOf Y T).natDegree < 12 :=
  rem_bound ht.monic ht.degree (by decide)

lemma l_bound {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12) : (lOf Y T).natDegree < 8 :=
  rem_bound (v_top hy ht).monic (v_top hy ht).degree (by decide)

lemma v_div_sq {Y T : R[X]} (ht : Centered T 12) :
    vOf Y T = Y /ₘ (T*T) := by
  have h1 := modByMonic_add_div Y T
  have h2 := modByMonic_add_div (Y /ₘ T) T
  have hr1 := rem_bound (p:=Y) ht.monic ht.degree (by decide : 0<12)
  have hr2 := p_bound (Y:=Y) ht
  have hdeg : (Y %ₘ T + T * pOf Y T).natDegree ≤ 23 := by
    have hh : (T*pOf Y T).natDegree≤23 := natDegree_mul_le.trans (by rw [ht.degree];omega)
    exact natDegree_add_le_of_le (show (Y %ₘ T).natDegree≤23 by omega) hh |>.trans (by simp)
  have hsq := ht.mul ht
  exact ((div_modByMonic_unique (vOf Y T) (Y %ₘ T + T * pOf Y T) hsq.monic
      ⟨by unfold vOf pOf; calc
            Y %ₘ T + T * ((Y /ₘ T) %ₘ T) + T*T*(Y /ₘ T /ₘ T)
              = Y %ₘ T + T * (((Y /ₘ T) %ₘ T) + T*(Y /ₘ T /ₘ T)) := by ring
            _ = Y := by rw [h2,h1],
        degree_lt_of_bound hdeg hsq.monic hsq.degree (by decide)⟩).1).symm

omit [Nontrivial R] in
lemma v_decompose (Y T : R[X]) :
    Y %ₘ T + T * pOf Y T + T*T*vOf Y T = Y := by
  unfold pOf vOf
  calc
   _ = Y %ₘ T + T * (((Y /ₘ T) %ₘ T) + T*((Y /ₘ T) /ₘ T)) := by ring
   _ = Y := by rw [modByMonic_add_div,modByMonic_add_div]

omit [Nontrivial R] in
lemma square_diff_bound {T E : R[X]} {k : ℕ} (ht : Centered T 12) (he : E.natDegree ≤ k) (hk : k ≤ 7) :
    ((T+E)*(T+E)-T*T).natDegree ≤ 12+k := by
  rw [show (T+E)*(T+E)-T*T = T*E+T*E+E*E by ring]
  have hTE : (T*E).natDegree ≤ 12+k := natDegree_mul_le.trans (by rw [ht.degree];omega)
  have hEE : (E*E).natDegree≤12+k := natDegree_mul_le.trans (by omega)
  have hTT : (T*E+T*E).natDegree≤12+k := by simpa only [max_self] using natDegree_add_le_of_le hTE hTE
  simpa only [max_self] using natDegree_add_le_of_le hTT hEE

omit [Nontrivial R] in
lemma square_diff_coeff {T E : R[X]} {k : ℕ} (ht : Centered T 12) (he : E.natDegree ≤ k) (hk : k ≤ 7) :
    ((T+E)*(T+E)-T*T).coeff (12+k) = 2*E.coeff k := by
  rw [show (T+E)*(T+E)-T*T = T*E+T*E+E*E by ring,coeff_add,coeff_add,
      high_coeff_mul ht.degree.le he,ht.top]
  rw [coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega : E.natDegree+E.natDegree < 12+k))]
  ring

lemma v_diff_div {Y T E : R[X]} {k : ℕ} (ht : Centered T 12) (he : E.natDegree ≤ k) (hk : k ≤ 7) :
    vOf Y (T+E)-vOf Y T =
      ((Y %ₘ (T*T)) - ((T+E)*(T+E)-T*T)*vOf Y T) /ₘ ((T+E)*(T+E)) := by
  have ht' := ht.add (q:=E) (by omega)
  have hs := ht.mul ht
  have hs' := ht'.mul ht'
  have H := modByMonic_add_div Y (T*T)
  rw [←v_div_sq ht] at H
  have H' : Y = (T+E)*(T+E)*vOf Y T +
      (Y %ₘ (T*T) - ((T+E)*(T+E)-T*T)*vOf Y T)  := by
    calc
      Y = Y %ₘ (T*T) + T*T*vOf Y T := H.symm
      _ = _ := by ring
  rw [v_div_sq ht']
  have HH := congrArg (fun z : R[X] => z /ₘ ((T+E)*(T+E))) H'
  rw [add_divByMonic,mul_divByMonic_cancel_left _ hs'.monic] at HH
  rw [HH]
  ring

lemma v_diff_bound {Y T E : R[X]} {k : ℕ} (hy : Centered Y 32)
    (ht : Centered T 12) (he : E.natDegree ≤ k) (hk : k ≤ 7) :
    (vOf Y (T+E)-vOf Y T).natDegree ≤ k-4 := by
  have ht' := ht.add (q:=E) (by omega)
  have hs := ht.mul ht
  have hs' := ht'.mul ht'
  have hb := square_diff_bound ht he hk
  have hv := v_top hy ht
  have hr := rem_bound (p:=Y) hs.monic hs.degree (by decide : 0<12+12)
  have hprod := natDegree_mul_le.trans (Nat.add_le_add hb hv.degree.le)
  have hh : (Y %ₘ (T*T) - ((T+E)*(T+E)-T*T)*vOf Y T).natDegree ≤ max 23 (20+k) := by
    exact (natDegree_sub_le_of_le (show (Y %ₘ (T*T)).natDegree≤max 23 (20+k) by omega) (show (((T+E)*(T+E)-T*T)*vOf Y T).natDegree≤max 23 (20+k) by omega)).trans (by simp)
  rw [v_diff_div ht he hk,natDegree_divByMonic _ hs'.monic,hs'.degree]
  omega

lemma v_diff_zero {Y T E : R[X]} {k : ℕ} (hy : Centered Y 32)
    (ht : Centered T 12) (he : E.natDegree ≤ k) (hk : k < 4) :
    vOf Y (T+E)=vOf Y T := by
  have ht' := ht.add (q:=E) (by omega)
  have hs := ht.mul ht
  have hs' := ht'.mul ht'
  have hb := square_diff_bound ht he (by omega)
  have hv := v_top hy ht
  have hr := rem_bound (p:=Y) hs.monic hs.degree (by decide : 0<12+12)
  have hprod := natDegree_mul_le.trans (Nat.add_le_add hb hv.degree.le)
  have hh : (Y %ₘ (T*T) - ((T+E)*(T+E)-T*T)*vOf Y T).natDegree ≤ 23 := by
    exact (natDegree_sub_le_of_le (show (Y %ₘ (T*T)).natDegree≤23 by omega) (show (((T+E)*(T+E)-T*T)*vOf Y T).natDegree≤23 by omega)).trans (by simp)
  apply sub_eq_zero.mp
  rw [v_diff_div ht he (by omega)]
  exact (divByMonic_eq_zero_iff hs'.monic).2 (degree_lt_of_bound hh hs'.monic hs'.degree (by decide))

lemma v_diff_coeff {Y T E : R[X]} {k : ℕ} (hy : Centered Y 32)
    (ht : Centered T 12) (he : E.natDegree ≤ k) (h4 : 4≤k) (hk : k≤7) :
    (vOf Y (T+E)).coeff (k-4) = (vOf Y T).coeff (k-4) - 2*E.coeff k := by
  have ht' := ht.add (q:=E) (by omega)
  have hs := ht.mul ht
  have hs' := ht'.mul ht'
  have hb := square_diff_bound ht he hk
  have hv := v_top hy ht
  let V := vOf Y T
  let A := (T+E)*(T+E)
  let B := A-T*T
  let p := Y %ₘ (T*T) - B*V
  have hd : (vOf Y (T+E)-V).natDegree ≤ k-4 := v_diff_bound hy ht he hk
  have hdiv : vOf Y (T+E)-V = p /ₘ A := v_diff_div ht he hk
  have heq := modByMonic_add_div p A
  rw [← hdiv] at heq
  have hrem : (p %ₘ A).natDegree < 24 := rem_bound (p:=p) hs'.monic hs'.degree (by decide : 0<12+12)
  have hr := rem_bound (p:=Y) hs.monic hs.degree (by decide : 0<12+12)
  have ec : 12+12+(k-4) = 12+k+8 := by omega
  have h := congrArg (fun z : R[X] => z.coeff (12+12+(k-4))) heq
  rw [coeff_add,coeff_eq_zero_of_natDegree_lt (by omega : (p %ₘ A).natDegree < 12+12+(k-4)),zero_add,
      high_coeff_mul hs'.degree.le hd,hs'.top,one_mul,coeff_sub] at h
  unfold p at h
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (by omega : (Y %ₘ (T*T)).natDegree < 12+12+(k-4)),zero_sub,ec,
      high_coeff_mul hb hv.degree.le,hv.top,mul_one,square_diff_coeff ht he hk] at h
  change (vOf Y (T+E)).coeff (k-4) - (vOf Y T).coeff (k-4) = -(2*E.coeff k) at h
  linear_combination h

end
end MultiplicationBudget.BRowBridge
