import BRowOutput
open Polynomial
namespace MultiplicationBudget.BRowBridge
open OrderedB
noncomputable section
variable {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]
set_option maxHeartbeats 1200000

omit [Nontrivial R] [Algebra ℚ R] in
lemma VW_slots {V W : R[X]} (hv : Centered V 8) (hw : Centered W 4) :
    (V*W).coeff 10=V.coeff 6+W.coeff 2 ∧ (V*W).coeff 9=V.coeff 5+W.coeff 1 ∧
    (V*W).coeff 7=V.coeff 3+V.coeff 6*W.coeff 1+V.coeff 5*W.coeff 2 := by
  have h : V*W=V*X^4+C (W.coeff 2)*(V*X^2)+C (W.coeff 1)*(V*X)+C (W.coeff 0)*V := by
    conv_lhs => rw [w_expand hw]
    ring
  have hz9:=coeff_eq_zero_above hv.degree.le (by decide : 8<9)
  have hz10:=coeff_eq_zero_above hv.degree.le (by decide : 8<10)
  rw [h]
  simp only [coeff_add,coeff_C_mul,coeff_mul_X_pow',coeff_mul_X]
  norm_num [hv.top,hv.prev (by decide),hz9,hz10]
  ring

lemma secD_seventh {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) :
    (secD Y w).coeff 7=(secC Y w).coeff 3+(secC Y w).coeff 6*(secD Y w).coeff 9+
      (secC Y w).coeff 5*(secD Y w).coeff 10-2*(secC Y w).coeff 6*(secC Y w).coeff 5 := by
  let T:=sectionT Y w
  let V:=secV Y w
  let W:=secW Y w
  let L:=lOf Y T
  have ht:=sectionT_ok hy w
  have hv:=v_top hy ht.cent
  have hw:=w_top hy ht.cent
  have hL6 : L.natDegree≤6 := degree_drop_of_coeff (Nat.le_of_lt_succ (l_bound hy ht.cent)) ht.L7 (by decide)
  have hT : T=V*W+L := by
    have H:=(modByMonic_add_div T V).symm
    change T=L+V*W at H;rw [H,add_comm]
  have hD (j : ℕ) (hj : 6<j) : (secD Y w).coeff j=(V*W).coeff j := by
    have H := dFactor_high (T:=T) hw w.t w.c w.s w.r (show 4<j by omega)
    change (secD Y w).coeff j=T.coeff j at H
    rw [H,hT,coeff_add,coeff_eq_zero_above hL6 hj,add_zero]
  obtain ⟨h10,h9,h7⟩:=VW_slots hv hw
  change (V*W).coeff 10=V.coeff 6+W.coeff 2 at h10
  change (V*W).coeff 9=V.coeff 5+W.coeff 1 at h9
  change (V*W).coeff 7=V.coeff 3+V.coeff 6*W.coeff 1+V.coeff 5*W.coeff 2 at h7
  rw [hD 7 (by decide),hD 9 (by decide),hD 10 (by decide),h10,h9,h7]
  rw [secC,cFactor_three,cFactor_high _ _ (by decide : 4<6),cFactor_high _ _ (by decide : 4<5)]
  change V.coeff 3+V.coeff 6*W.coeff 1+V.coeff 5*W.coeff 2 =
    V.coeff 3+V.coeff 6*(V.coeff 5+W.coeff 1)+V.coeff 5*(V.coeff 6+W.coeff 2)-2*V.coeff 6*V.coeff 5
  ring

/-- The actual original 13+8+8+2 coordinate order, not a permutation or
a different choice of low-readout gauges. -/
def pack (C8 D : R[X]) (x : R) (U V : R[X]) (β : R) (L : R[X]) : AffineB.Labels R :=
 ![C8.coeff 0,C8.coeff 4,D.coeff 0,D.coeff 4,D.coeff 8,x,U.coeff 0,U.coeff 4,
 V.coeff 0,V.coeff 4,β,L.coeff 0,L.coeff 4,
 C8.coeff 5,C8.coeff 1,D.coeff 9,D.coeff 5,D.coeff 1,U.coeff 1,V.coeff 1,L.coeff 1,
 C8.coeff 6,C8.coeff 2,D.coeff 10,D.coeff 6,D.coeff 2,U.coeff 2,V.coeff 2,L.coeff 2,
 C8.coeff 3,D.coeff 3]

omit [Nontrivial R] [Algebra ℚ R] in
lemma low_expand {p : R[X]} (hp : lowSpace p) :
    p=lin4 (p.coeff 1) (p.coeff 2) (p.coeff 4)+C (p.coeff 0) := by
  ext j
  by_cases h : j≤4
  · interval_cases j <;> simp [lin4,lin2,coeff_C_mul,coeff_X_pow,hp.2]
  · rw [coeff_eq_zero_above hp.1 (by omega)]
    simp [lin4,lin2,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,show j≠4 by omega,show j≠2 by omega,show j≠1 by omega,show j≠0 by omega]

omit [Nontrivial R] [Algebra ℚ R] in
lemma pack_octic {C8 D U V L : R[X]} {x β : R} (hc:Centered C8 8) :
    AffineB.octic (pack C8 D x U V β L)=C8 := by
  ext j
  by_cases h : j≤8
  · interval_cases j <;> simp [AffineB.octic,pack,lin4,lin2,coeff_C_mul,coeff_X_pow,hc.top,hc.prev (by decide)]
  · rw [coeff_eq_zero_above hc.degree.le (by omega)]
    simp [AffineB.octic,pack,lin4,lin2,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,
      show j≠8 by omega,show j≠6 by omega,show j≠5 by omega,show j≠4 by omega,show j≠3 by omega,show j≠2 by omega,show j≠1 by omega,show j≠0 by omega]

omit [Nontrivial R] [Algebra ℚ R] in
lemma pack_twelfth {C8 D U V L : R[X]} {x β : R} (hd:Centered D 12)
    (h7:D.coeff 7=C8.coeff 3+C8.coeff 6*D.coeff 9+C8.coeff 5*D.coeff 10-2*C8.coeff 6*C8.coeff 5) :
    AffineB.twelfth (pack C8 D x U V β L)=D := by
  ext j
  by_cases h : j≤12
  · interval_cases j <;> simp only [AffineB.twelfth,lin4,lin2,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] <;> norm_num [AffineB.seventh,pack,hd.top,hd.prev (by decide),h7]
  · rw [coeff_eq_zero_above hd.degree.le (by omega)]
    simp [AffineB.twelfth,pack,lin4,lin2,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,
      show j≠12 by omega,show j≠10 by omega,show j≠9 by omega,show j≠8 by omega,show j≠7 by omega,
      show j≠6 by omega,show j≠5 by omega,show j≠4 by omega,show j≠3 by omega,show j≠2 by omega,show j≠1 by omega,show j≠0 by omega]

omit [Nontrivial R] [Algebra ℚ R] in
lemma pack_adj {C8 D U V L : R[X]} {x β : R} (hU : lowSpace U) :
    AffineB.adj (pack C8 D x U V β L)=U := by
  change lin4 (U.coeff 1) (U.coeff 2) (U.coeff 4)+C (U.coeff 0)=U
  exact (low_expand hU).symm
omit [Nontrivial R] [Algebra ℚ R] in
lemma pack_term {C8 D U V L : R[X]} {x β : R} (hV : lowSpace V) :
    AffineB.term (pack C8 D x U V β L)=V := by
  change lin4 (V.coeff 1) (V.coeff 2) (V.coeff 4)+C (V.coeff 0)=V
  exact (low_expand hV).symm
omit [Nontrivial R] [Algebra ℚ R] in
lemma pack_low {C8 D U V L : R[X]} {x β : R} (hL : lowSpace L) :
    AffineB.residual (pack C8 D x U V β L)=L := by
  change lin4 (L.coeff 1) (L.coeff 2) (L.coeff 4)+C (L.coeff 0)=L
  exact (low_expand hL).symm

def recover (Y : R[X]) (w : RowInput R) : AffineB.Labels R :=
  pack (secC Y w) (secD Y w) w.x (secU Y w) (secTerm Y w) (secBeta Y w) (secLow Y w)

theorem recover_correct {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) :
    Y-AffineB.F (recover Y w)=secD Y w*spillS (secS Y w)+spillR (secRsub Y w) := by
  unfold AffineB.F recover
  rw [pack_octic (secC_center hy w),pack_twelfth (secD_center hy w) (secD_seventh hy w),
    pack_adj (secU_support hy w),pack_term (secTerm_low hy w),pack_low (secLow_low hy w)]
  exact spill_identity Y w

theorem rows_zero_iff {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) :
    rows Y w=0 ↔ AffineB.F (recover Y w)=Y := by
  constructor
  · intro hr
    have h (i:Fin 11): rows Y w i=0 := by rw [hr];rfl
    have eS:spillS (secS Y w)=0 := by
      have h1:=h 0;have h2:=h 1;have h3:=h 2;have h4:=h 3
      change (secS Y w).coeff 7=0 at h1
      change (secS Y w).coeff 6=0 at h2
      change (secS Y w).coeff 5=0 at h3
      change (secS Y w).coeff 3=0 at h4
      simp [spillS,h1,h2,h3,h4]
    have eR:spillR (secRsub Y w)=0 := by
      have h1:=h 4;have h2:=h 5;have h3:=h 6;have h4:=h 7;have h5:=h 8;have h6:=h 9;have h7:=h 10
      change (secRsub Y w).coeff 11=0 at h1
      change (secRsub Y w).coeff 10=0 at h2
      change (secRsub Y w).coeff 9=0 at h3
      change (secRsub Y w).coeff 7=0 at h4
      change (secRsub Y w).coeff 6=0 at h5
      change (secRsub Y w).coeff 5=0 at h6
      change (secRsub Y w).coeff 3=0 at h7
      simp [spillR,h1,h2,h3,h4,h5,h6,h7]
    have hh:=recover_correct hy w
    rw [eS,eR,mul_zero,add_zero,sub_eq_zero] at hh
    exact hh.symm
  · intro h
    have e:=recover_correct hy w
    rw [h,sub_self] at e
    have hD:=secD_center hy w
    have hR : (spillR (secRsub Y w)).natDegree≤11 := by unfold spillR;compute_degree!
    have hd:=div_modByMonic_unique (f:=0) (spillS (secS Y w)) (spillR (secRsub Y w))
      hD.monic ⟨by rw [add_comm,← e],degree_lt_of_bound hR hD.monic hD.degree (by decide)⟩
    have hSzero : spillS (secS Y w)=0 := by simpa using hd.1.symm
    have hRzero : spillR (secRsub Y w)=0 := by simpa using hd.2.symm
    have hS (j:ℕ) := congrArg (fun z:R[X]=>z.coeff j) hSzero
    have hR' (j:ℕ) := congrArg (fun z:R[X]=>z.coeff j) hRzero
    funext i
    fin_cases i
    · change (secS Y w).coeff 7=0
      simpa [spillS,coeff_C_mul,coeff_X_pow] using hS 7
    · change (secS Y w).coeff 6=0
      simpa [spillS,coeff_C_mul,coeff_X_pow] using hS 6
    · change (secS Y w).coeff 5=0
      simpa [spillS,coeff_C_mul,coeff_X_pow] using hS 5
    · change (secS Y w).coeff 3=0
      simpa [spillS,coeff_C_mul,coeff_X_pow] using hS 3
    · change (secRsub Y w).coeff 11=0
      simpa [spillR,coeff_C_mul,coeff_X_pow] using hR' 11
    · change (secRsub Y w).coeff 10=0
      simpa [spillR,coeff_C_mul,coeff_X_pow] using hR' 10
    · change (secRsub Y w).coeff 9=0
      simpa [spillR,coeff_C_mul,coeff_X_pow] using hR' 9
    · change (secRsub Y w).coeff 7=0
      simpa [spillR,coeff_C_mul,coeff_X_pow] using hR' 7
    · change (secRsub Y w).coeff 6=0
      simpa [spillR,coeff_C_mul,coeff_X_pow] using hR' 6
    · change (secRsub Y w).coeff 5=0
      simpa [spillR,coeff_C_mul,coeff_X_pow] using hR' 5
    · change (secRsub Y w).coeff 3=0
      simpa [spillR,coeff_C_mul,coeff_X_pow] using hR' 3

#print axioms recover_correct
#print axioms rows_zero_iff
end
end MultiplicationBudget.BRowBridge
