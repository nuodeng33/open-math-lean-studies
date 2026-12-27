import SecondPoleLinkMiddleRange

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000

variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

/-- At and above the square threshold the sixth coefficient gives
a uniform bound for the unscaled odd shift and its leading equation. -/
theorem far_six (t c s r f O L K W P V H : F) (B : Γ)
    (h2 : v 2=1) (ht : 1<v t) (hc : v t^2≤v c) (hb : 0<B)
    (hs : v s≤1) (hf : v f≤B)
    (hO : v O≤B) (hL : v L≤B) (hK : v K≤B) (hW : v W≤B)
    (hP : v P≤1) (hV : v V≤1) (hH : v H<B)
    (h : 2*c*r-t^2*f=c*H-O-t*L+s*K+s^2*W+r*(P-2*V*s)) :
    v r≤B ∧ v (2*r-(t^2/c)*f)<B := by
  have hp := zero_lt_one.trans ht
  have htc := (show v t<v t^2 by rw [pow_two];exact lt_mul_of_one_lt_left hp ht).trans_le hc
  have hl := ht.trans htc
  have hcp := zero_lt_one.trans hl
  have hc0 := (_root_.map_ne_zero v).mp hcp.ne'
  let M := max B (v r)
  have hb' : B≤M := le_max_left _ _
  have hm := hb.trans_le hb'
  have lift (x y : F) (hx : v x<v c) (hy : v y≤M) : v (x*y)<v c*M := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left hy zero_le).trans_lt (mul_lt_mul_of_pos_right hx hm)
  have h₁ : v (c*H)<v c*M := by
    rw [map_mul]
    exact mul_lt_mul_of_pos_left (hH.trans_le hb') hcp
  have h₂ := (hO.trans hb').trans_lt (lt_mul_of_one_lt_left hm hl)
  have h₃ := lift t L htc (hL.trans hb')
  have h₄ := lift s K (hs.trans_lt hl) (hK.trans hb')
  have h₅ := lift (s^2) W (by rw [map_pow];exact (pow_le_one₀ zero_le hs).trans_lt hl) (hW.trans hb')
  have h₆ : v (r*(P-2*V*s))<v c*M := by
    rw [mul_comm]
    apply lift _ _ _ (le_max_right _ _)
    apply v.map_sub_lt (hP.trans_lt hl)
    rw [map_mul,map_mul,h2,one_mul]
    exact ((mul_le_of_le_one_left zero_le hV).trans hs).trans_lt hl
  have hx : v (2*c*r-t^2*f)<v c*M := by
    rw [h]
    exact v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_sub_lt (v.map_sub_lt h₁ h₂) h₃)
      h₄) h₅) h₆
  rw [show 2*c*r-t^2*f=c*(2*r-(t^2/c)*f) by field_simp,map_mul] at hx
  have he := (mul_lt_mul_iff_right₀ hcp).mp hx
  have hfr : v ((t^2/c)*f)≤B := by
    rw [map_mul,map_div₀,map_pow]
    exact (mul_le_of_le_one_left zero_le ((div_le_one₀ hcp).mpr hc)).trans hf
  have hr : v r≤B := by
    by_contra! hgt
    have hM : M=v r := max_eq_right hgt.le
    have hh := v.map_add_lt (he.trans_eq hM) (hfr.trans_lt hgt)
    rw [sub_add_cancel,map_mul,h2,one_mul] at hh
    exact hh.false
  exact ⟨hr,he.trans_eq (max_eq_left hr)⟩

theorem far_eta (t c s r h l j e : F) (A B : Γ)
    (h2 : v 2=1) (ht : 1<v t) (hc : v t^2≤v c) (ha : A≤1) (hm : 0<A*B)
    (hs : v s≤A) (hr : v r≤B) (hh : v h≤A*B) (hl : v l≤A*B) (hj : v j≤A*B)
    (hrow : 0=h-t*j+s*l-c*e+2*s*r) : v e<A*B := by
  have hp := zero_lt_one.trans ht
  have htc := (show v t<v t^2 by rw [pow_two];exact lt_mul_of_one_lt_left hp ht).trans_le hc
  have hcp := zero_lt_one.trans (ht.trans htc)
  have lift (x : F) (hx : v x≤A*B) : v x<v c*(A*B) :=
    hx.trans_lt (lt_mul_of_one_lt_left hm (ht.trans htc))
  have h1 : v (t*j)<v c*(A*B) := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left hj zero_le).trans_lt (mul_lt_mul_of_pos_right htc hm)
  have h2' : v (s*l)≤A*B := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (hs.trans ha)).trans hl
  have h3 : v (2*s*r)≤A*B := by
    rw [map_mul,map_mul,h2,one_mul]
    exact mul_le_mul hs hr zero_le zero_le
  have h' := v.map_add_lt (v.map_add_lt (v.map_sub_lt (lift _ hh) h1) (lift _ h2')) (lift _ h3)
  rw [show h-t*j+s*l+2*s*r=c*e by linear_combination -hrow,map_mul] at h'
  exact (mul_lt_mul_iff_right₀ hcp).mp h'


theorem far_eta_scaled (t c s r h l j e : F) (A B : Γ)
    (h2 : v 2=1) (ht : 1<v t) (ha : A≤1) (hm : 0<A*B)
    (hs : v s≤A) (hr : v r≤B) (hh : v h≤A*B) (hl : v l≤A*B) (hj : v j≤A*B)
    (hrow : 0=h-t*j+s*l-c*e+2*s*r) :
    v (c/t^2*e)<A*B := by
  have hp := zero_lt_one.trans ht
  have h2' : v (s*l)≤A*B := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (hs.trans ha)).trans hl
  have h3 : v (2*s*r)≤A*B := by
    rw [map_mul,map_mul,h2,one_mul]
    exact mul_le_mul hs hr zero_le zero_le
  have h' := v.map_add_le (v.map_add_le hh h2') h3
  have h'' : v (c*e)≤v t*(A*B) := by
    rw [show c*e=h+s*l+2*s*r-t*j by linear_combination hrow]
    apply v.map_sub_le (h'.trans (le_mul_of_one_le_left zero_le ht.le))
    rw [map_mul]
    exact mul_le_mul_of_nonneg_left hj zero_le
  rw [show c/t^2*e=c*e/t^2 by ring,map_div₀,map_pow,div_lt_iff₀ (pow_pos hp 2),
    mul_comm (A*B),pow_two]
  exact h''.trans_lt (mul_lt_mul_of_pos_right (lt_mul_of_one_lt_left hp ht) hm)

theorem far_tight (t c s r f O L K W P V H : F) (B : Γ)
    (h2 : v 2=1) (ht : 1<v t) (hb : 0<B)
    (hs : v s≤1) (hr : v r≤B) (hf : v f≤B)
    (hO : v O≤B) (hL : v L≤B) (hK : v K≤B) (hW : v W≤B)
    (hP : v P≤1) (hV : v V≤1) (hH : v (c/t^2*H)<B)
    (h : 2*c*r-t^2*f=c*H-O-t*L+s*K+s^2*W+r*(P-2*V*s)) :
    v (c/t^2*r)≤B ∧ v (2*(c/t^2)*r-f)<B := by
  have hp := zero_lt_one.trans ht
  have ht0 := (_root_.map_ne_zero v).mp hp.ne'
  have hlt : v t<v t^2 := by rw [pow_two];exact lt_mul_of_one_lt_left hp ht
  have nice (x : F) (hx : v x≤B) : v x<v t^2*B :=
    hx.trans_lt (lt_mul_of_one_lt_left hb (ht.trans hlt))
  have hc : v (c*H)<v t^2*B := by
    rw [show c/t^2*H=c*H/t^2 by ring,map_div₀,map_pow,div_lt_iff₀ (pow_pos hp 2),mul_comm B] at hH
    exact hH
  have h1 : v (t*L)<v t^2*B := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left hL zero_le).trans_lt (mul_lt_mul_of_pos_right hlt hb)
  have h2' : v (s*K)≤B := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le hs).trans hK
  have h3 : v (s^2*W)≤B := by
    rw [map_mul,map_pow]
    exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hs)).trans hW
  have h4 : v (r*(P-2*V*s))≤B := by
    rw [map_mul]
    refine (mul_le_of_le_one_right zero_le ?_).trans hr
    apply v.map_sub_le hP
    rw [map_mul,map_mul,h2,one_mul]
    exact (mul_le_of_le_one_left zero_le hV).trans hs
  have h5 := v.map_add_lt (v.map_add_lt (v.map_add_lt
    (v.map_sub_lt (v.map_sub_lt hc (nice _ hO)) h1) (nice _ h2')) (nice _ h3)) (nice _ h4)
  rw [←h,show 2*c*r-t^2*f=t^2*(2*(c/t^2)*r-f) by field_simp,map_mul,map_pow] at h5
  have h6 := (mul_lt_mul_iff_right₀ (pow_pos hp 2)).mp h5
  have h7 := v.map_add_le h6.le hf
  rw [sub_add_cancel,mul_assoc,map_mul,h2,one_mul] at h7
  exact ⟨h7,h6⟩

#print axioms far_eta_scaled
#print axioms far_tight


theorem far_pair (t c a f s O L D P H : F) (M : Γ)
    (h2 : v 2=1) (h3 : v 3=1)
    (ht : 1<v t) (hc : v t^2≤v c) (hm : 0<M)
    (hs : v s≤M) (hO : v O≤M) (hL : v L≤M)
    (hD : v D≤M) (hP : v P≤M) (hH : v H≤M)
    (h : 0=O+t*L+t^2*D-t^3*(8*a+3*(s/t))-c*P-2*c*t*f+2*t^2*H) :
    v (8*(t^2/c)*a+2*f)<M := by
  have hp := zero_lt_one.trans ht
  have htc := (show v t<v t^2 by rw [pow_two];exact lt_mul_of_one_lt_left hp ht).trans_le hc
  have hcp := zero_lt_one.trans (ht.trans htc)
  have hc0 := (_root_.map_ne_zero v).mp hcp.ne'
  have ht0 := (_root_.map_ne_zero v).mp hp.ne'
  have he : c*t*(8*(t^2/c)*a+2*f)=O+t*L+t^2*D-3*t^2*s-c*P+2*t^2*H := by
    linear_combination (norm := (field_simp;ring)) h
  have lift (x y : F) (hx : v x≤v c) (hy : v y≤M) : v (x*y)≤v c*M := by
    rw [map_mul]
    exact mul_le_mul hx hy zero_le zero_le
  have h1 : v (t^2)≤v c := by rw [map_pow];exact hc
  have h2' : v (2*t^2)≤v c := by rw [map_mul,h2,one_mul];exact h1
  have h3' : v (3*t^2)≤v c := by rw [map_mul,h3,one_mul];exact h1
  have hh : v (c*t*(8*(t^2/c)*a+2*f))≤v c*M := by
    rw [he]
    exact v.map_add_le (v.map_sub_le (v.map_sub_le (v.map_add_le (v.map_add_le
      (hO.trans (le_mul_of_one_le_left zero_le (ht.trans htc).le))
      (lift _ _ htc.le hL)) (lift _ _ h1 hD)) (lift _ _ h3' hs))
      (lift _ _ le_rfl hP)) (lift _ _ h2' hH)
  rw [map_mul,map_mul] at hh
  exact (mul_lt_mul_iff_right₀ (mul_pos hcp hp)).mp
    (hh.trans_lt (mul_lt_mul_of_pos_right (lt_mul_of_one_lt_right hcp ht) hm))

#print axioms far_pair

#print axioms far_six
#print axioms far_eta
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
