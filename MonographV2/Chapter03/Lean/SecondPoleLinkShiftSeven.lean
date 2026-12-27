import SecondPoleLinkShiftScales

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

theorem shift_seven_read (p : ShiftForm (DualNumber K)) (t c s r : DualNumber K)
    (ht : t.snd=0) (hc : c.snd=0) (hs : s.snd=0) (hr : r.fst=0)
    (hn : p.N=0) (h : p.row t c s r 0 0=0) :
    let x := s.fst
    let y := t.fst
    let z := r.snd
    let b := c.fst
    0=p.O.snd+y*p.L.snd+y^2*p.D.snd+b*p.Cc.snd+
      x*(p.U.snd+y*p.Xs.snd)+z*(p.V.fst+y*p.Xr.fst)+x*z*p.Z.fst := by
  unfold ShiftForm.row at h
  rw [hn,mul_zero,add_zero,mul_zero,sub_zero,mul_zero,sub_zero,mul_zero,sub_zero] at h
  have hh := congrArg TrivSqZeroExt.snd h
  simp only [TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,TrivSqZeroExt.snd_add,
    TrivSqZeroExt.snd_zero,
    show ∀ a b : DualNumber K, (a*b).snd=a.fst*b.snd+a.snd*b.fst from fun _ _ => rfl,
    pow_two,ht,hc,hs,hr,mul_zero,zero_mul,zero_add,add_zero] at hh
  dsimp only
  linear_combination -hh

theorem shift_seven_small (t c s r O L D Cc U V Xs Xr Z : K)
    (hs : 1<v s) (ht : v t<v s) (ht₂ : v t^2<v s) (hc : v c<v s)
    (hr : v r<1) (ho : v O≤1) (hl : v L≤1) (hd : v D≤1) (he : v Cc≤1)
    (hv : v V≤1) (hx : v (t*Xs)<1) (hy : v Xr≤1) (hz : v Z≤1)
    (h : 0=O+t*L+t^2*D+c*Cc+s*(U+t*Xs)+r*(V+t*Xr)+s*r*Z) : v U<1 := by
  have small (x y : K) (ha : v x<v s) (hb : v y≤1) : v (x*y)<v s := by
    rw [map_mul];exact (mul_le_of_le_one_right zero_le hb).trans_lt ha
  have hA := v.map_add_lt (v.map_add_lt (v.map_add_lt (ho.trans_lt hs) (small _ _ ht hl))
    (small (t^2) _ (by rwa [map_pow]) hd)) (small _ _ hc he)
  have hB : v (s*(t*Xs))<v s := by
    rw [map_mul];exact mul_lt_of_lt_one_right (zero_lt_one.trans hs) hx
  have hC : v (r*(V+t*Xr))<v s := by
    rw [mul_comm]
    exact small _ _ (v.map_add_lt (hv.trans_lt hs) (small _ _ ht hy)) hr.le
  have hD : v (s*r*Z)<v s := by
    apply small _ _ _ hz
    rw [map_mul];exact mul_lt_of_lt_one_right (zero_lt_one.trans hs) hr
  have h' : v (s*U)<v s := by
    rw [show s*U= -(O+t*L+t^2*D+c*Cc+s*(t*Xs)+r*(V+t*Xr)+s*r*Z) by
          linear_combination -h,v.map_neg]
    exact v.map_add_lt (v.map_add_lt (v.map_add_lt hA hB) hC) hD
  rw [map_mul] at h'
  exact (mul_lt_mul_iff_right₀ (zero_lt_one.trans hs)).mp (by rw [mul_one];exact h')

variable {R : Type} [CommRing R] [Nontrivial R]

omit [Nontrivial R] in
theorem shift_seven_coeff {T V W P L O : R[X]} (hv : Centered V 8) (hw : Centered W 4) :
    let f := shiftForm T V W P L O 7
    f.N=0 ∧ f.Xs= -2*L.coeff 5 ∧
      f.U=0-P.coeff 5+P.coeff 11*T.coeff 6+
        V.coeff 5*(P.coeff 8-T.coeff 9*P.coeff 11)+V.coeff 6*(P.coeff 7-P.coeff 11*T.coeff 8) := by
  have hz : V.coeff 7=0 := hv.prev (by decide)
  have hw' : W.coeff 3=0 := hw.prev (by decide)
  have hw6 := coeff_eq_zero_above hw.degree.le (by decide : 4<6)
  have hj : (shiftOrigin V P).natDegree≤3 := by unfold shiftOrigin;compute_degree!
  have hj5 := coeff_eq_zero_above hj (by decide : 3<5)
  dsimp only
  refine ⟨?_,?_,?_⟩
  · change V.coeff 7-2*W.coeff (7-4)=0
    rw [hz,show W.coeff (7-4)=0 from hw',mul_zero,sub_zero]
  · change cut V (shiftCross V W P L 1) 7= -2*L.coeff 5
    rw [cut,hz,mul_zero,sub_zero,shiftCross,coeff_sub,coeff_add,coeff_sub,coeff_zero,
      coeff_C_mul,coeff_C_mul,coeff_X_pow_mul',coeff_X_pow_mul',coeff_X_pow_mul']
    norm_num [hw6,hj5]
  change cut V (shiftColumn T P 1) 7+cut V (X^2*V) 7*(P.coeff 8-T.coeff 9*P.coeff 11)+
    cut V (X*V) 7*(P.coeff 7-P.coeff 11*T.coeff 8)=_
  simp only [cut,hz,mul_zero,sub_zero,shiftColumn,coeff_add,coeff_sub,coeff_zero,
    coeff_C_mul,coeff_X_pow_mul',coeff_X_mul]
  norm_num

#print axioms shift_seven_read
#print axioms shift_seven_small
#print axioms shift_seven_coeff
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
