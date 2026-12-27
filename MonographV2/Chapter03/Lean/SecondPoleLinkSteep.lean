import SecondPoleLinkFarBounds

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

theorem deep_small_f (t δ k p f : K) (M : Γ) (h2 : v 2=1)
    (hd : v δ≤1) (hl : v (t*δ)≤1) (hk : v k≤M) (hp : v p≤M)
    (he : v (p+2*t*f-t*δ*k)≤v δ*M) : v (t*f)≤M := by
  have h := v.map_sub_le (v.map_add_le (he.trans (mul_le_of_le_one_left zero_le hd))
    (show v (t*δ*k)≤M by rw [map_mul];exact (mul_le_of_le_one_left zero_le hl).trans hk)) hp
  rwa [show p+2*t*f-t*δ*k+t*δ*k-p=2*(t*f) by ring,map_mul,h2,one_mul] at h

theorem deep_times (t c e : K) (M : Γ)
    (ht : 0<v t) :
    v (c*e)≤v t*M ↔ v (t*(c/t^2*e))≤M := by
  have ht0 := (_root_.map_ne_zero v).mp ht.ne'
  rw [show t*(c/t^2*e)=c*e/t by field_simp,map_div₀,div_le_iff₀ ht,mul_comm M]

theorem deep_times' (t c e : K) (M : Γ)
    (ht : 0<v t) (hc : 0<v c) :
    v (c*e)≤v t*M ↔ v (t*e)≤v (t^2/c)*M := by
  rw [map_mul,map_mul,map_div₀,map_pow,div_mul_eq_mul_div,le_div_iff₀ hc,
    pow_two,mul_assoc,mul_assoc (v t) (v t) M,mul_comm (v e)]
  exact (mul_le_mul_iff_right₀ ht).symm

theorem deep_scaled_s (t c f s : K) (M : Γ) (h2 : v 2=1)
    (ht : 0<v t)
    (hf : v (t*f)≤M) (he : v (2*c*s-t^2*f)≤v t*M) :
    v (t*(c/t^2*s))≤M := by
  have h := v.map_add_le he (show v (t^2*f)≤v t*M by
    rw [pow_two,mul_assoc,map_mul];exact mul_le_mul_of_nonneg_left hf zero_le)
  rw [sub_add_cancel,mul_assoc,map_mul,h2,one_mul] at h
  exact (deep_times v t c s M ht).mp h

theorem deep_small_j (t c x H J P : K) (M : Γ)
    (h6 : v 6=1) (ht : 0<v t) (hc : 0<v c) (hm : 0<M)
    (hx : v (t^2/c)<v x) (hδ : v (t^2/c)≤1)
    (hη : v (t*(x*H))<v (t^2/c)*M) (hp : v (c*P)≤v t*M)
    (he : H*x^2=6*P+6*x*J) : v (t*J)<M := by
  have h₁ := hη.trans_le (mul_le_of_le_one_left zero_le hδ)
  have h₂ := (deep_times' v t c P M ht hc).mp hp
  have h₃ := h₂.trans_lt (mul_lt_mul_of_pos_right hx hm)
  have h₄ : v (x*(t*(x*H)))<v x*M := by
    rw [map_mul];exact mul_lt_mul_of_pos_left h₁ (zero_le.trans_lt hx)
  have h := v.map_sub_lt h₄ (show v (6*(t*P))<v x*M by rw [map_mul,h6,one_mul];exact h₃)
  rw [show x*(t*(x*H))-6*(t*P)=6*(x*(t*J)) by linear_combination t*he,
    map_mul,h6,one_mul,map_mul] at h
  exact (mul_lt_mul_iff_right₀ (zero_le.trans_lt hx)).mp h

#print axioms deep_small_f
#print axioms deep_times
#print axioms deep_times'
#print axioms deep_scaled_s
#print axioms deep_small_j
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

theorem deep_small_seven (t c a b f g r s e J H O L Q E : K) (A B : Γ)
    (ht : 1<v t) (hc : v t^2<v c) (hn : ∀ n : ℕ, n≠0 → v n=1)
    (ha : v a≤A) (hb : v b≤B) (hf : v f≤A) (hg : v g≤B)
    (htf : v (t*f)≤A) (htg : v (t*g)≤B) (hts : v (t*s)≤A) (htr : v (t*r)≤B)
    (he : v (c*e)≤v t*(A*B))
    (hj : v (t*(24*J+72*(a*g+b*f)-12*(3*e)))≤A*B)
    (ho : v O≤A*B) (hl : v L≤A*B) (hq : v Q≤A*B) (hE : v E≤1)
    (h : 0=t^2*(6*e-4*J-24*(a*g+b*f)-16*(a*r+b*s)-8*(t/c)*(f*r+g*s))-
        4*c*H+c*e*E+O+t*L+t^2*(t/c)^2*Q) :
    v (c*H)≤v t*(A*B) := by
  let M := A*B
  have h₄ : v 4=1 := hn 4 (by decide)
  have h₆ : v 6=1 := hn 6 (by decide)
  have h₈ : v 8=1 := hn 8 (by decide)
  have h₁₆ : v 16=1 := hn 16 (by decide)
  have htp := zero_lt_one.trans ht
  have hcp := (pow_pos htp 2).trans hc
  have hδ : v (t^2/c)≤1 := by rw [map_div₀,map_pow];exact (div_le_one₀ hcp).mpr hc.le
  have hπ : v (t/c)≤1 := by
    rw [map_div₀]
    exact (div_le_one₀ hcp).mpr ((by rw [pow_two];exact le_mul_of_one_le_left zero_le ht.le :
      v t≤v t^2).trans hc.le)
  have htπ : v (t*(t/c))≤1 := by rw [←mul_div_assoc,←pow_two];exact hδ
  have lift (x : K) (hx : v x≤M) : v (t*x)≤v t*M := by
    rw [map_mul];exact mul_le_mul_of_nonneg_left hx zero_le
  have mixed (x y : K) (hx : v x≤A) (hy : v y≤B) : v (t*(x*r+y*s))≤M := by
    rw [show t*(x*r+y*s)=x*(t*r)+(t*s)*y by ring]
    apply v.map_add_le
    · rw [map_mul];exact mul_le_mul hx htr zero_le zero_le
    rw [map_mul];exact mul_le_mul hts hy zero_le zero_le
  have hx : v (t*(a*g+b*f))≤M := by
    rw [show t*(a*g+b*f)=a*(t*g)+(t*f)*b by ring]
    apply v.map_add_le
    · rw [map_mul];exact mul_le_mul ha htg zero_le zero_le
    rw [map_mul];exact mul_le_mul htf hb zero_le zero_le
  have h₁ : v (t*(6*e-4*J-24*(a*g+b*f)))≤M := by
    have h₀ := v.map_add_le hj (show v (72*(t*(a*g+b*f)))≤M by
      rw [map_mul,show v 72=1 from hn 72 (by decide),one_mul];exact hx)
    rw [show t*(24*J+72*(a*g+b*f)-12*(3*e))+72*(t*(a*g+b*f))=
      -6*(t*(6*e-4*J-24*(a*g+b*f))) by ring,map_mul,v.map_neg,h₆,one_mul] at h₀
    exact h₀
  have h₂ : v (t*(16*(a*r+b*s)))≤M := by
    rw [mul_left_comm,map_mul,h₁₆,one_mul]
    exact mixed a b ha hb
  have h₃ : v (t*(8*(t/c)*(f*r+g*s)))≤M := by
    rw [mul_left_comm,map_mul,map_mul,h₈,one_mul]
    exact (mul_le_of_le_one_left zero_le hπ).trans (mixed f g hf hg)
  have hu := lift _ (v.map_sub_le (v.map_sub_le h₁ h₂) h₃)
  have hm := v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le hu (show v (c*e*E)≤v t*M by
    rw [map_mul];exact (mul_le_of_le_one_right zero_le hE).trans he))
    (ho.trans (le_mul_of_one_le_left zero_le ht.le))) (lift L hl))
    (show v (t^2*(t/c)^2*Q)≤v t*M by
      rw [←mul_pow,map_mul,map_pow]
      exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le htπ)).trans
        (hq.trans (le_mul_of_one_le_left zero_le ht.le)))
  have hH : v (4*(c*H))≤v t*M := by
    convert hm using 2
    linear_combination h
  rwa [map_mul,h₄,one_mul] at hH

#print axioms deep_small_seven
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

theorem steep_entry (t δ p f k : K) (M : Γ)
    (hm : 0<M) (ht : 1<v t) (hl : 1<v (t*δ)) (hp : v p≤M)
    (h : v (p+2*t*f-t*δ*k)≤v δ*M) : v (2*f-δ*k)<v δ*M := by
  have htp := zero_lt_one.trans ht
  have hdp : 0<v δ := by
    rw [map_mul] at hl
    exact pos_of_mul_pos_right (zero_lt_one.trans hl) zero_le
  have h₁ := h.trans_lt (lt_mul_of_one_lt_left (mul_pos hdp hm) ht)
  have h₂ := hp.trans_lt (lt_mul_of_one_lt_left hm hl)
  rw [map_mul,mul_assoc] at h₂
  have h₃ := v.map_sub_lt h₁ h₂
  rw [show p+2*t*f-t*δ*k-p=t*(2*f-δ*k) by ring,map_mul] at h₃
  exact (mul_lt_mul_iff_right₀ htp).mp h₃

theorem steep_product (δ f a k : K) (A : Γ)
    (h2 : v 2=1) (h8 : v 8=1) (ha : v a=A) (hA : 0<A)
    (hf : v (2*f-δ*(-8*a))<v δ*A) (hk : v (f*k)≤A) : v (δ*k)≤1 := by
  have h : v (δ*(-8*a))=v δ*A := by rw [map_mul,map_mul,v.map_neg,h8,one_mul,ha]
  have h' := v.map_add_eq_of_lt_left (hf.trans_eq h.symm)
  rw [show δ*(-8*a)+(2*f-δ*(-8*a))=2*f by ring,h,map_mul,h2,one_mul] at h'
  rw [map_mul,h',mul_comm (v δ),mul_assoc,←map_mul] at hk
  exact (mul_le_mul_iff_right₀ hA).mp (hk.trans (mul_one A).ge)

theorem steep_near (δ k y : K) (M : Γ)
    (hd : 0<v δ) (hk : v (δ*k)≤1)
    (hy : v y<v δ*M) : v (y*k)<M := by
  have h : v (y*k)*v δ<v δ*M := by
    rw [map_mul,mul_assoc,mul_comm (v k),←map_mul]
    exact (mul_le_of_le_one_right zero_le hk).trans_lt hy
  rw [mul_comm] at h
  exact (mul_lt_mul_iff_right₀ hd).mp h

theorem steep_impossible (a b H f D k δ : K) (A B : Γ)
    (hn : ∀ n : ℕ, n≠0 → v n=1)
    (ha : v a=A) (hb : v b=B) (hp : 0<A) (hd : 0<v δ)
    (hH : v H<A*B)
    (hf : v (2*f-δ*(-8*a))<v δ*A)
    (hD : v (2*D-δ*(8*H-1152*a*b))<v δ*(A*B))
    (h₁ : v (-8*a+f*k)<A)
    (h₃ : v (1920*a*b-8*H+D*k)<A*B) : False := by
  have h₂ : v 2=1 := hn 2 (by decide)
  have h₈ : v 8=1 := hn 8 (by decide)
  have h₀ : v (f*k)≤A := by
    have hh := v.map_sub_le h₁.le (show v (-8*a)≤A by rw [map_mul,v.map_neg,h₈,one_mul,ha])
    rwa [add_sub_cancel_left] at hh
  have hk := steep_product v δ f a k A h₂ h₈ ha hp hf h₀
  have hq : 0<B := pos_of_mul_pos_right (zero_le.trans_lt hH) zero_le
  have small (n : ℕ) (hn' : n≠0) (x : K) (h : v x<A*B) : v (n*x)<A*B := by
    rw [map_mul,hn n hn',one_mul];exact h
  have times (x : K) (h : v x<A) : v (b*x)<A*B := by
    rw [map_mul,hb,mul_comm];exact mul_lt_mul_of_pos_right h hq
  have h₄ := times _ (steep_near v δ k _ A hd hk hf)
  have h₅ := steep_near v δ k _ (A*B) hd hk hD
  have h₆ : v (δ*k*H)<A*B := by
    rw [map_mul];exact (mul_le_of_le_one_left zero_le hk).trans_lt hH
  have h := v.map_sub_lt (v.map_add_lt (v.map_sub_lt (v.map_sub_lt
      (small 2 (by decide) _ h₃) (small 288 (by decide) _ (times _ h₁))) h₅)
    (small 144 (by decide) _ h₄)) (small 8 (by decide) _ h₆)
  have h' := v.map_add_lt h (small 16 (by decide) _ hH)
  have bad : v (6144*(a*b))<A*B := by
    convert h' using 2
    ring
  rw [map_mul,show v 6144=1 from hn 6144 (by decide),one_mul,map_mul,ha,hb] at bad
  exact bad.false

#print axioms steep_entry
#print axioms steep_product
#print axioms steep_near
#print axioms steep_impossible
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
