import SecondPoleLinkMiddleRange

/-! Pure direction bounds on the side |c| ≤ |t| of a quartic pole. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

/-- The same weighted comparison works even if c=0. The preliminary
bound M can include either displacement before its size has been proved. -/
theorem near_pair (t c a f s O L D P H : F) (M : Γ)
    (h2 : v 2=1) (ht : 1<v t) (hc : v c≤v t) (hm : 0<M)
    (hf : v f≤M) (hO : v O≤M) (hL : v L≤M)
    (hD : v D≤M) (hP : v P≤M) (hH : v H≤M)
    (h : 0=O+t*L+t^2*D-t^3*(8*a+3*s)-c*P-2*c*t*f+2*t^2*H) :
    v (8*a+3*s)<M := by
  have hp := zero_lt_one.trans ht
  have h1 : v t<v t^2 := by rw [pow_two];exact lt_mul_of_one_lt_left hp ht
  have h2' : v t^2<v t^3 := by rw [pow_succ (v t) 2];exact lt_mul_of_one_lt_right (pow_pos hp 2) ht
  have lift (x y : F) (hx : v x≤v t^2) (hy : v y≤M) : v (x*y)<v t^3*M := by
    rw [map_mul]
    exact (mul_le_mul hx hy zero_le zero_le).trans_lt (mul_lt_mul_of_pos_right h2' hm)
  have hct : v (2*c*t)≤v t^2 := by
    rw [map_mul,map_mul,h2,one_mul,pow_two]
    exact mul_le_mul_of_nonneg_right hc zero_le
  have he : t^3*(8*a+3*s)=O+t*L+t^2*D-c*P-2*c*t*f+2*t^2*H := by linear_combination h
  have h' : v (t^3*(8*a+3*s))<v t^3*M := by
    rw [he]
    have ho : v O<v t^3*M := hO.trans_lt (lt_mul_of_one_lt_left hm (ht.trans (h1.trans h2')))
    exact v.map_add_lt (v.map_sub_lt (v.map_sub_lt
      (v.map_add_lt (v.map_add_lt ho (lift t L h1.le hL))
        (lift _ _ (map_pow v t 2).le hD))
      (lift _ _ (hc.trans h1.le) hP)) (lift _ _ hct hf)) (lift (2*t^2) H (by rw [map_mul,h2,one_mul,map_pow]) hH)
  rw [map_mul,map_pow] at h'
  exact (mul_lt_mul_iff_right₀ (pow_pos hp 3)).mp h'

theorem near_decouple (a s : F) (D : Γ) (h3 : v 3=1) (h8 : v 8=1)
    (ha : v a≤D) (h : v (8*a+3*s)<max D (v s)) :
    v s≤D ∧ v (8*a+3*s)<D := by
  have hs : v s≤D := by
    by_contra! hg
    rw [max_eq_right hg.le] at h
    have hl : v (8*a)<v s := by rw [map_mul,h8,one_mul];exact ha.trans_lt hg
    have he := v.map_sub_lt h hl
    rw [add_sub_cancel_left,map_mul,h3,one_mul] at he
    exact he.false
  rw [max_eq_left hs] at h
  exact ⟨hs,h⟩

theorem near_fourth (t c s r h l j e : F) (A B : Γ)
    (h2 : v 2=1) (ht : 1<v t) (hc : v c≤v t) (hs : v s≤v t)
    (ha : 0<A) (hb : 0<B)
    (hh : v h≤A*B) (hl : v l≤A*B) (hj : v j≤A*B) (he : v e≤A*B)
    (hz : 0=h-t*j+s*l-c*e+2*s*r) :
    v (s/t)*v (r/t)<A*B := by
  have hp := zero_lt_one.trans ht
  have hm := mul_pos ha hb
  have h1 : v t<v t^2 := by rw [pow_two];exact lt_mul_of_one_lt_left hp ht
  have lift (x y : F) (hx : v x≤v t) (hy : v y≤A*B) : v (x*y)<v t^2*(A*B) := by
    rw [map_mul]
    exact (mul_le_mul hx hy zero_le zero_le).trans_lt (mul_lt_mul_of_pos_right h1 hm)
  have h' : v (2*s*r)<v t^2*(A*B) := by
    rw [show 2*s*r=c*e-(h-t*j+s*l) by linear_combination -hz]
    have hh' := hh.trans_lt (lt_mul_of_one_lt_left hm (ht.trans h1))
    exact v.map_sub_lt (lift _ _ hc he) (v.map_add_lt
      (v.map_sub_lt hh' (lift _ _ le_rfl hj)) (lift _ _ hs hl))
  rw [map_mul,map_mul,h2,one_mul,mul_comm (v t^2)] at h'
  rw [map_div₀,map_div₀,div_mul_div_comm,←pow_two,div_lt_iff₀ (pow_pos hp 2)]
  exact h'


theorem near_disappears (t c s r f a h l k w p z e : F) (M : Γ)
    (h2 : v 2=1) (h3 : v 3=1) (h8 : v 8=1)
    (ht : 1<v t) (hc : v c≤v t) (hm : 0<M)
    (hs : v (s/t)<1) (hr : v (r/t)<M)
    (hh : v h≤M) (hl : v l≤M) (hk : v k≤M) (hw : v w≤M)
    (hp : v p≤1) (hz : v z≤1) (he : v e≤M)
    (hrow : 2*c*r-t^2*f=c*e-h-t*l+s*k+s^2*w+r*(p-2*z*s))
    (hpair : v (8*a+3*(r/t))<M) : v a<M ∧ v f<M := by
  have htp := zero_lt_one.trans ht
  have hs' : v s<v t := (div_lt_one₀ htp).mp (by rw [←map_div₀];exact hs)
  have hr' : v r<M*v t := (div_lt_iff₀ htp).mp (by rw [←map_div₀];exact hr)
  have ht2 : v t<v t^2 := by rw [pow_two];exact lt_mul_of_one_lt_left htp ht
  have hlt : v (3*(r/t))<M := by rw [map_mul,h3,one_mul];exact hr
  constructor
  · have h' := v.map_sub_lt hpair hlt
    rwa [add_sub_cancel_right,map_mul,h8,one_mul] at h'
  have lift (x y : F) (hx : v x≤v t) (hy : v y≤M) : v (x*y)<v t^2*M := by
    rw [map_mul]
    exact (mul_le_mul hx hy zero_le zero_le).trans_lt (mul_lt_mul_of_pos_right ht2 hm)
  have quad : v (s^2*w)<v t^2*M := by
    rw [map_mul,map_pow]
    exact (mul_le_mul_of_nonneg_left hw zero_le).trans_lt
      (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hs' zero_le (by decide : 2≠0)) hm)
  have tagged (x : F) (hx : v x≤v t) : v (x*r)<v t^2*M := by
    rw [map_mul,pow_two,mul_assoc,mul_comm (v t) M]
    exact (mul_le_mul_of_nonneg_right hx zero_le).trans_lt (mul_lt_mul_of_pos_left hr' htp)
  have cr : v (2*c*r)<v t^2*M := tagged _ (by rw [map_mul,h2,one_mul];exact hc)
  have pr : v (r*(p-2*z*s))<v t^2*M := by
    rw [mul_comm]
    apply tagged
    refine v.map_sub_le (hp.trans ht.le) ?_
    rw [map_mul,map_mul,h2,one_mul]
    exact (mul_le_of_le_one_left zero_le hz).trans hs'.le
  have hlt' := hh.trans_lt (lt_mul_of_one_lt_left hm (ht.trans ht2))
  have h : v (2*c*r-t^2*f)<v t^2*M := by
    rw [hrow]
    exact v.map_add_lt (v.map_add_lt (v.map_add_lt
      (v.map_sub_lt (v.map_sub_lt (lift _ _ hc he) hlt') (lift _ _ le_rfl hl))
      (lift _ _ hs'.le hk)) quad) pr
  have H := v.map_sub_lt cr h
  rw [sub_sub_cancel,map_mul,map_pow] at H
  exact (mul_lt_mul_iff_right₀ (pow_pos htp 2)).mp H

#print axioms near_disappears

#print axioms near_pair
#print axioms near_decouple
#print axioms near_fourth

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

