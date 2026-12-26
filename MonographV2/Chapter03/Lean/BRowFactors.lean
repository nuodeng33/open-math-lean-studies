import BRowNextCoeff
open Polynomial
namespace MultiplicationBudget.BRowBridge
open OrderedB
noncomputable section
variable {R : Type} [CommRing R] [Nontrivial R]
set_option maxHeartbeats 1000000

def wbar (V W : R[X]) : R[X] :=
  X^4 + C (V.coeff 6-W.coeff 2)*X^2 + C (V.coeff 5-W.coeff 1)*X

def hVW (V W : R[X]) :=
  V.coeff 3-V.coeff 6*W.coeff 1-V.coeff 5*W.coeff 2+2*W.coeff 2*W.coeff 1

def lowCorr (V W : R[X]) (x u : R) : R[X] := C x * wbar V W + C u

def cFactor (V W : R[X]) (x u : R) : R[X] := V - lowCorr V W x u

def dFactor (T W : R[X]) (t c s r : R) : R[X] :=
  T + C t*W + C s*X^2 + C r*X + C c

omit [Nontrivial R] in
lemma w_expand {W : R[X]} (hw : Centered W 4) :
    W = X^4 + C (W.coeff 2)*X^2 + C (W.coeff 1)*X + C (W.coeff 0) := by
  ext j
  by_cases hj : j≤4
  · interval_cases j <;> simp [coeff_C_mul,coeff_X_pow,hw.top,hw.prev (by decide : 0<4)]
  · rw [coeff_eq_zero_above hw.degree.le (by omega)]
    simp [coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,show j≠4 by omega,show j≠2 by omega,show j≠1 by omega,show j≠0 by omega]

omit [Nontrivial R] in
lemma wbar_bound (V W : R[X]) : (wbar V W).natDegree ≤ 4 := by
  unfold wbar
  compute_degree!
lemma wbar_top (V W : R[X]) : Centered (wbar V W) 4 := by
  unfold wbar
  exact (centered_X_four.add (by have := monomial_bound (V.coeff 6-W.coeff 2) 2;omega)).add
    (by
      have h : (C (V.coeff 5-W.coeff 1)*X).natDegree≤1 := by simpa only [pow_one] using monomial_bound (V.coeff 5-W.coeff 1) 1
      omega)

omit [Nontrivial R] in
lemma wbar_mul_slots {V W : R[X]} (hv : Centered V 8) (hw : Centered W 4) :
    (V-W*wbar V W).natDegree≤4 ∧ (V-W*wbar V W).coeff 3=hVW V W := by
  let A:=V.coeff 6
  let B:=V.coeff 5
  let k:=W.coeff 2
  let l:=W.coeff 1
  let q:=W.coeff 0
  have hexp : W*wbar V W =
      X^8+C A*X^6+C B*X^5+C (q+k*(A-k))*X^4+
       C (k*(B-l)+l*(A-k))*X^3+C (l*(B-l)+q*(A-k))*X^2+C (q*(B-l))*X := by
    have E := w_expand hw
    nth_rw 1 [E]
    simp only [wbar,A,B,k,l,q,map_add,map_sub,map_mul]
    ring
  have hbound : (W*wbar V W).natDegree≤8 := natDegree_mul_le.trans (by rw [hw.degree];have := wbar_bound V W;omega)
  have hsub := bound_sub_same hv.degree.le hbound
  have he (j : ℕ) (hj : j=5∨j=6∨j=7∨j=8) : (V-W*wbar V W).coeff j=0 := by
    rcases hj with rfl|rfl|rfl|rfl <;> rw [coeff_sub,hexp] <;> simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X] <;> norm_num [A,B,hv.top,hv.prev (by decide : 0<8)]
  refine ⟨?_,?_⟩
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    by_cases hh : j≤8
    · exact he j (by omega)
    · exact coeff_eq_zero_above hsub (by omega)
  · rw [coeff_sub,hexp]
    simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
    norm_num [hVW,A,B,k,l]
    ring

omit [Nontrivial R] in
lemma lowCorr_bound (V W : R[X]) (x u : R) : (lowCorr V W x u).natDegree≤4 := by
  exact bound_add_same ((natDegree_C_mul_le ..).trans (wbar_bound V W)) (by rw [natDegree_C];omega)
omit [Nontrivial R] in
lemma lowCorr_prev (V W : R[X]) (x u : R) : (lowCorr V W x u).coeff 3=0 := by
  rw [lowCorr,coeff_add,coeff_C_mul,show (wbar V W).coeff 3=0 by unfold wbar; simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]; norm_num,coeff_C]; simp
omit [Nontrivial R] in
lemma cFactor_center {V W : R[X]} (hv : Centered V 8) (x u : R) : Centered (cFactor V W x u) 8 := by
  rw [cFactor,sub_eq_add_neg]
  exact hv.add (by rw [natDegree_neg];have := lowCorr_bound V W x u;omega)
omit [Nontrivial R] in
lemma cFactor_high {V W : R[X]} (x u : R) {j : ℕ} (hj : 4<j) :
    (cFactor V W x u).coeff j=V.coeff j := by
  rw [cFactor,coeff_sub,coeff_eq_zero_above (lowCorr_bound V W x u) hj,sub_zero]
omit [Nontrivial R] in
lemma cFactor_three (V W : R[X]) (x u : R) : (cFactor V W x u).coeff 3=V.coeff 3 := by
  rw [cFactor,coeff_sub,lowCorr_prev,sub_zero]

omit [Nontrivial R] in
lemma dFactor_delta_bound {T W : R[X]} (hw : Centered W 4) (t c s r : R) :
    (dFactor T W t c s r-T).natDegree≤4 := by
  rw [show dFactor T W t c s r-T=C t*W+C s*X^2+C r*X+C c by unfold dFactor;ring]
  have h : (C t*W).natDegree≤4 := (natDegree_C_mul_le ..).trans hw.degree.le
  have h2 : (C s*X^2 : R[X]).natDegree≤4 := (monomial_bound s 2).trans (by decide)
  have h1 : (C r*X : R[X]).natDegree≤4 := (show (C r*X : R[X]).natDegree≤1 by simpa only [pow_one] using monomial_bound r 1).trans (by decide)
  exact bound_add_same (bound_add_same (bound_add_same h h2) h1) (by rw [natDegree_C];omega)

omit [Nontrivial R] in
lemma dFactor_delta_prev {T W : R[X]} (hw : Centered W 4) (t c s r : R) :
    (dFactor T W t c s r-T).coeff 3=0 := by
  simp [dFactor,coeff_C_mul,coeff_X_pow,hw.prev (by decide : 0<4)]

omit [Nontrivial R] in
lemma dFactor_center {T W : R[X]} (ht : Centered T 12) (hw : Centered W 4) (t c s r : R) :
    Centered (dFactor T W t c s r) 12 := by
  rw [← show T+(dFactor T W t c s r-T)=dFactor T W t c s r by ring]
  exact ht.add (by have := dFactor_delta_bound (T:=T) hw t c s r;omega)

omit [Nontrivial R] in
lemma dFactor_high {T W : R[X]} (hw : Centered W 4) (t c s r : R) {j:ℕ} (hj:4<j) :
    (dFactor T W t c s r).coeff j=T.coeff j := by
  have h:=coeff_eq_zero_above (dFactor_delta_bound (T:=T) hw t c s r) hj
  rw [coeff_sub] at h
  exact sub_eq_zero.mp h

#print axioms wbar_mul_slots
end
end MultiplicationBudget.BRowBridge
