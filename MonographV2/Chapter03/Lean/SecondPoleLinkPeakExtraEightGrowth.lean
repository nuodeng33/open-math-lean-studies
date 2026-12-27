import SecondPoleLinkPeakExtraTenRows

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Ten
noncomputable section
set_option maxHeartbeats 1750000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {t c s r p g a : K}


theorem Pair.tiny_shift (h : Pair v t c s r p g a)
    (big : 1<v s) (lt : v t<v s) (hc : v c≤v s) (hp : v p<1) :
    v r<1 := by
  obtain ⟨O,J,W,o,j,w,eq⟩ := h.eleven
  have sp := zero_lt_one.trans big
  have low : v (s*p)<v s := by rw [map_mul];exact mul_lt_of_lt_one_right sp hp
  have q : v (2*s*r)<v s := by
    rw [show 2*s*r=c*p-(O-t*J+s*p*W) by linear_combination -eq]
    apply v.map_sub_lt
    · rw [map_mul]
      exact (mul_le_mul_of_nonneg_right hc zero_le).trans_lt (mul_lt_of_lt_one_right sp hp)
    exact v.map_add_lt (v.map_sub_lt (o.trans_lt big)
      ((right (x:=t) le_rfl j).trans_lt lt)) ((right (x:=s*p) le_rfl w).trans_lt low)
  rw [map_mul,map_mul,h.two,one_mul] at q
  exact (mul_lt_mul_iff_right₀ sp).mp (q.trans_eq (mul_one _).symm)

theorem Row.tiny_square {f : K} (h : Row v t c s 0 f s)
    (big : 1<v s) (lt : v t<v s) (sq : v t^2≤v s) (hc : v c≤v s)
    (hf : v f<1) (three : v 3=1) : v t^2<v s := by
  have sp := zero_lt_one.trans big
  have high : v s<v s^2 := by rw [pow_two];exact lt_mul_of_one_lt_right sp big
  have st {x : Γ} (hx : x≤v s) : x*v t<v s^2 := by
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_right hx zero_le).trans_lt (mul_lt_mul_of_pos_left lt sp)
  have z : v 0≤v s := by rw [map_zero];exact sp.le
  have sr : v s*v 0<v s^2 := by rw [map_zero,mul_zero];exact pow_pos sp _
  have q := h.strict (big.trans high) (lt.trans high) (sq.trans_lt high)
    (by rw [pow_succ];exact st sq) (hc.trans_lt high) (st hc) high (st le_rfl)
    (z.trans_lt high) (st z) sr (st (by rw [map_zero,mul_zero];exact sp.le))
  have tiny : v (s^2*f)<v s^2 := by
    rw [map_mul,map_pow]
    exact mul_lt_of_lt_one_right (pow_pos sp 2) hf
  have e := v.map_sub_lt q tiny
  rw [add_sub_cancel_left,map_mul,map_mul,map_pow,three,one_mul,pow_two (v s)] at e
  exact (mul_lt_mul_iff_left₀ sp).mp e

theorem Row.tiny_product (h : Row v t c s r g r)
    (big : 1<v s) (lt : v t<v s) (sq : v t^2<v s) (hc : v c≤v s)
    (hr : v r≤1) (hg : v g<1) (three : v 3=1) : v t*v g<1 := by
  rcases le_or_gt (v t) 1 with ht|ht
  · exact (mul_le_of_le_one_left zero_le ht).trans_lt hg
  have tp := zero_lt_one.trans ht
  have sp := zero_lt_one.trans big
  let d := v s^2/v t
  have st : v s*v t<d := by
    apply (lt_div_iff₀ tp).mpr
    rw [mul_assoc,←pow_two,pow_two (v s)]
    exact mul_lt_mul_of_pos_left sq sp
  have hi : v s<d := (lt_mul_of_one_lt_right sp ht).trans st
  have low {x : Γ} (a : x≤v s) : x*v t<d :=
    (mul_le_mul_of_nonneg_right a zero_le).trans_lt st
  have sr := mul_le_of_le_one_right sp.le hr
  have q := h.strict (big.trans hi) (lt.trans hi) (sq.trans hi)
    (by rw [pow_succ];exact low sq.le) (hc.trans_lt hi) (low hc) hi st
    ((hr.trans big.le).trans_lt hi) (low (hr.trans big.le)) (sr.trans_lt hi) (low sr)
  have tiny : v (3*t^2*r)<d := by
    rw [map_mul,map_mul,map_pow,three,one_mul]
    exact (mul_le_of_le_one_right zero_le hr).trans_lt (sq.trans hi)
  have e := v.map_sub_lt q tiny
  rw [add_sub_cancel_right,map_mul,map_pow] at e
  have k := (lt_div_iff₀ tp).mp e
  rw [mul_assoc,mul_comm (v g)] at k
  exact (mul_lt_mul_iff_right₀ (pow_pos sp 2)).mp (k.trans_eq (mul_one _).symm)

#print axioms Pair.tiny_shift
#print axioms Row.tiny_square
#print axioms Row.tiny_product
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Ten
