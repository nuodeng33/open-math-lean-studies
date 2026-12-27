import SecondPoleLinkShiftThird
import SecondPoleLinkShiftScales

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 19000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

/-- The sixth and corrected third coefficients have a common strict
estimate after removing cs and cr by the upper two equations. -/
theorem disp_read (t c s r f a Q O L D N Cc H U V Xs Xr Z G : K) (T : Γ)
    (h3 : v 3=1) (hT : 1≤T) (ht : v t≤T) (hs : T<v s) (hc : v c<v s)
    (hr : v r<1) (ha : v a<v s)
    (ho : v O≤1) (hl : v L≤1) (hd : v D≤1) (hn : v N≤1)
    (he : v Cc≤1) (hh : v H≤1) (hv : v V≤1) (hy : v Xr≤1)
    (hz : v Z≤1) (hg : v G≤1)
    (h : 0=O+t*L+t^2*D+t^3*N+c*Cc+c*t*H+s*(U+t*Xs)+r*(V+t*Xr)+s*r*Z+s*r*t*G-
      s^2*f-s*Q-3*t^2*a) :
    v (s*f+Q-(U+t*Xs))<T^2 := by
  have hp := zero_lt_one.trans_le hT
  have hsp := hp.trans hs
  have ht₂ : T≤T^2 := by rw [pow_two];exact le_mul_of_one_le_right zero_le hT
  have ht₃ : v (t^3)<v s*T^2 := by
    rw [map_pow]
    refine (pow_le_pow_left₀ zero_le ht 3).trans_lt ?_
    rw [pow_succ' T 2]
    exact mul_lt_mul_of_pos_right hs (pow_pos hp 2)
  have hj : T^2<v s*T^2 := lt_mul_of_one_lt_left (pow_pos hp 2) (hT.trans_lt hs)
  have hsu := le_mul_of_one_le_right (show 0≤v s from zero_le) (hT.trans ht₂)
  have small (x y : K) (ha : v x<v s*T^2) (hb : v y≤1) : v (x*y)<v s*T^2 := by
    rw [map_mul];exact (mul_le_of_le_one_right zero_le hb).trans_lt ha
  have times (x y : K) (hx : v x<v s) (hy : v y≤T^2) : v (x*y)<v s*T^2 := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left hy zero_le).trans_lt
      (mul_lt_mul_of_pos_right hx (pow_pos hp 2))
  have tt : v (t^2)≤T^2 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le ht _
  have hct := times c t hc (ht.trans ht₂)
  have ho' := v.map_add_lt (v.map_add_lt (v.map_add_lt
    (v.map_add_lt (v.map_add_lt (ho.trans_lt ((hT.trans ht₂).trans_lt hj))
      (small _ _ (ht.trans_lt (ht₂.trans_lt hj)) hl))
    (small _ _ (tt.trans_lt hj) hd)) (small _ _ ht₃ hn)) (small _ _ (hc.trans_le hsu) he))
    (small _ _ hct hh)
  have hr' : v (r*(V+t*Xr))<v s*T^2 := by
    rw [mul_comm]
    exact small _ _ (v.map_add_lt (hv.trans_lt ((hT.trans ht₂).trans_lt hj))
      (small _ _ (ht.trans_lt (ht₂.trans_lt hj)) hy)) hr.le
  have hsr : v (s*r)<v s := by
    rw [map_mul];exact mul_lt_of_lt_one_right hsp hr
  have ha' : v (3*t^2*a)<v s*T^2 := by
    rw [mul_comm]
    exact times a _ ha (by rw [map_mul,h3,one_mul];exact tt)
  apply (mul_lt_mul_iff_right₀ hsp).mp
  rw [←map_mul,show s*(s*f+Q-(U+t*Xs))=
      O+t*L+t^2*D+t^3*N+c*Cc+c*t*H+r*(V+t*Xr)+s*r*Z+s*r*t*G-3*t^2*a
      by linear_combination h]
  exact v.map_sub_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt ho' hr')
    (small _ _ (hsr.trans_le hsu) hz))
    (small _ _ (times _ _ hsr (ht.trans ht₂)) hg)) ha'

theorem disp_bound (s f Q U t Xs : K) (T : Γ) (hT : 1≤T) (ht : v t≤T)
    (hu : v U≤1) (hx : v Xs≤1) (h : v (s*f+Q-(U+t*Xs))<T^2) :
    v (s*f+Q)≤T^2 ∧ (1<T → v (s*f+Q)<T^2) := by
  have hh : v (U+t*Xs)≤T := by
    apply v.map_add_le (hu.trans hT)
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le hx).trans ht
  have ht₂ : T≤T^2 := by rw [pow_two];exact le_mul_of_one_le_right zero_le hT
  refine ⟨?_,?_⟩
  · have h' := v.map_add_le h.le (hh.trans ht₂)
    rwa [sub_add_cancel] at h'
  intro hT'
  have ht' : T<T^2 := by rw [pow_two];exact lt_mul_of_one_lt_right (zero_lt_one.trans hT') hT'
  have h' := v.map_add_lt h (hh.trans_lt ht')
  rwa [sub_add_cancel] at h'

#print axioms disp_read
#print axioms disp_bound
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
