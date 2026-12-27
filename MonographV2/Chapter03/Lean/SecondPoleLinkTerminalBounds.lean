import SecondPoleLinkMiddleRange

/-! First-order bounds at the order-two center. No equality between
the terminal scale and the intermediate scale is assumed. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1500000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

theorem terminal_product (a b z μ A B : Γ)
    (hm : μ<1) (hz : z≤A*B) (hA : μ*z≤A) (hB : μ≤B)
    (hp : 0<A) (hq : 0<B) (hz' : 0<z)
    (ha : a < A ∨ a ≤ z) (hb : b < B ∨ b ≤ 1) :
    μ*(max a z*max b 1)<A*B := by
  have hmz : μ*z<A*B := (mul_lt_of_lt_one_left hz' hm).trans_le hz
  have ha' : μ*max a z<A*B ∧ μ*max a z≤A := by
    rcases le_total a z with h|h
    · rw [max_eq_right h]
      exact ⟨hmz,hA⟩
    rw [max_eq_left h]
    rcases ha with h'|h'
    · refine ⟨?_,(mul_le_of_le_one_left zero_le hm.le).trans h'.le⟩
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left hB zero_le).trans_lt (mul_lt_mul_of_pos_right h' hq)
    exact ⟨(mul_le_mul_of_nonneg_left h' zero_le).trans_lt hmz,
      (mul_le_mul_of_nonneg_left h' zero_le).trans hA⟩
  rw [←mul_assoc]
  rcases le_total b 1 with h|h
  · rw [max_eq_right h,mul_one]
    exact ha'.1
  rw [max_eq_left h]
  rcases hb with hb|hb
  · exact (mul_le_mul_of_nonneg_right ha'.2 zero_le).trans_lt (mul_lt_mul_of_pos_left hb hp)
  exact (mul_le_of_le_one_right zero_le hb).trans_lt ha'.1

variable (v : Valuation K Γ)

/-- The genuine high quadratic singles out the vanishing direction at
the next scale. The first two hypotheses on h₀ and h₁ are strict only
after multiplication by the small X or μ. -/
theorem terminal_first_bound (μ x f g H h₀ h₁ : K) (M N : Γ)
    (h₂ : v 2=1) (h₄ : v 4=1) (h₆ : v 6=1)
    (hp : 0<M) (hx : v (μ*x)<1) (hm : v μ≤M) (hX : v (μ*x)≤M)
    (hη : v (μ*(x*H))≤M*N) (hh : v μ*v (3*h₀-2*f*g)<N) (hj : v μ*v h₁<N)
    (ht : H*x^2=6*h₀+6*x*h₁) :
    v ((μ*f)*(μ*g))<M*N := by
  have h : 4*((μ*f)*(μ*g))=(μ*x)*(μ*(x*H))-6*(μ*x)*(μ*h₁)-
      2*μ*(μ*(3*h₀-2*f*g)) := by
    linear_combination -μ^2*ht
  have hs (a b : K) (ha : v a≤M) (hb : v b<N) : v (a*b)<M*N := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right ha zero_le).trans_lt (mul_lt_mul_of_pos_left hb hp)
  have hN : 0<N := zero_le.trans_lt hh
  have hr : v (4*((μ*f)*(μ*g)))<M*N := by
    rw [h]
    apply v.map_sub_lt
    · apply v.map_sub_lt
      · rw [map_mul]
        exact (mul_le_mul_of_nonneg_left hη zero_le).trans_lt
          (mul_lt_of_lt_one_left (mul_pos hp hN) hx)
      exact hs _ _ (by rw [map_mul,h₆,one_mul];exact hX) (by rw [map_mul];exact hj)
    exact hs _ _ (by rw [map_mul,h₂,one_mul];exact hm) (by rw [map_mul];exact hh)
  rwa [map_mul,h₄,one_mul] at hr

#print axioms terminal_product
#print axioms terminal_first_bound

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 13000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

/-- A common estimate for the two pure columns at the center. In the
second column the H term, coming from xH, is strictly smaller than its
naive grade because it has a factor V₆. -/
theorem terminal_direction (μ t c s z f B O L E W P V H : K)
    (hμ : μ=c/t^2) (hm : v μ<1) (ht : 1<v t) (hc : v t<v c)
    (hcenter : (v μ)^2*v t=1) (hb : 0<v B) (h2 : v 2=1)
    (hs : v (μ*s)≤1) (hz : v (μ*z)≤v B)
    (hO : v O≤v B) (hL : v L≤v B) (hE : v E≤v B)
    (hW : v W≤v B) (hP : v P≤1) (hV : v V≤1) (hH : v H<v B)
    (h : 2*c*z-t^2*f=c*H-O-t*L+s*E+s^2*W+z*(P-2*V*s)) :
    v (2*μ*z-f)<v μ*v B := by
  have htp := zero_lt_one.trans ht
  have ht0 := (_root_.map_ne_zero v).mp htp.ne'
  have hcp := htp.trans hc
  have hmp : 0<v μ := by rw [hμ,map_div₀,map_pow];exact div_pos hcp (pow_pos htp 2)
  have hsm : v μ*v s≤1 := by rwa [map_mul] at hs
  have hzp : v μ*v z≤v B := by rwa [map_mul] at hz
  have hss : v s^2≤v t := by
    apply (mul_le_mul_iff_right₀ (pow_pos hmp 2)).mp
    rw [hcenter,←mul_pow]
    exact pow_le_one₀ zero_le hsm
  have hst : v s≤v t := by
    apply (mul_le_mul_iff_right₀ (pow_pos hmp 2)).mp
    rw [hcenter,pow_two,mul_assoc]
    exact (mul_le_of_le_one_right zero_le hsm).trans hm.le
  have hp : v μ*v (P-2*V*s)≤1 := by
    rw [←map_mul,mul_sub]
    apply v.map_sub_le
    · rw [map_mul]
      exact (mul_le_of_le_one_right zero_le hP).trans hm.le
    rw [mul_left_comm,map_mul,map_mul,h2,one_mul,map_mul]
    exact (mul_le_of_le_one_left zero_le hV).trans hsm
  have hzp' : v (z*(P-2*V*s))≤v t*v B := by
    apply (mul_le_mul_iff_right₀ (pow_pos hmp 2)).mp
    rw [←mul_assoc ((v μ)^2) (v t),hcenter,one_mul,map_mul,pow_two,mul_mul_mul_comm]
    exact (mul_le_of_le_one_right zero_le hp).trans hzp
  have hsmul (x y : K) (hx : v x≤v t) (hy : v y≤v B) : v (x*y)<v c*v B := by
    rw [map_mul]
    exact (mul_le_mul hx hy zero_le zero_le).trans_lt (mul_lt_mul_of_pos_right hc hb)
  have hright : v (2*c*z-t^2*f)<v c*v B := by
    rw [h]
    apply v.map_add_lt _ (hzp'.trans_lt (mul_lt_mul_of_pos_right hc hb))
    apply v.map_add_lt _ (hsmul (s^2) W (by rw [map_pow];exact hss) hW)
    apply v.map_add_lt _ (hsmul s E hst hE)
    apply v.map_sub_lt _ (hsmul t L le_rfl hL)
    apply v.map_sub_lt
    · rw [map_mul]
      exact mul_lt_mul_of_pos_left hH hcp
    exact hO.trans_lt (lt_mul_of_one_lt_left hb (ht.trans hc))
  have hc' : 2*c*z-t^2*f=t^2*(2*μ*z-f) := by rw [hμ];field_simp
  have hc'' : v c=v t^2*v μ := by
    rw [hμ,map_div₀,map_pow,mul_div_cancel₀ _ (pow_pos htp 2).ne']
  rw [hc',map_mul,map_pow,hc'',mul_assoc ((v t)^2) (v μ) (v B)] at hright
  exact (mul_lt_mul_iff_right₀ (pow_pos htp 2)).mp hright

#print axioms terminal_direction

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

theorem terminal_lift_u (μ δ A B x u a f s c₀ c₁ c₂ : K)
    (h2 : v 2=1) (h16 : v 16=1) (hA : 0<v A)
    (hm : v μ<1) (hp : v μ≤v δ) (hX : v (μ*x)<1) (hXδ : v (μ*x)≤v δ)
    (ha : v a≤v A) (hf : v (μ*f)=v A)
    (hs : v (2*μ^2*s-μ*f)<v μ*v A)
    (hb : v μ*v B≤v A) (h₀ : v c₀≤v B) (h₁ : v c₁≤v B) (h₂ : v c₂≤v B)
    (hrow : c₀+x*c₁+x^2*c₂+x^3*(-8*a)+f*u-x*s=0) :
    v (2*μ^2*u-μ*x)<v δ := by
  let X := μ*x
  have h : (2*μ^2*u-X)*(μ*f)=X*(2*μ^2*s-μ*f)-
      2*(μ^2*(μ*c₀)+X*μ*(μ*c₁)+X^2*(μ*c₂))+16*X^3*a := by
    unfold X
    linear_combination 2*μ^3*hrow
  have hpd : 0<v δ := by
    have hf' := hf.ge
    rw [map_mul] at hf'
    have hμ : 0<v μ := pos_of_mul_pos_left (hA.trans_le hf') zero_le
    exact hμ.trans_le hp
  have hsmall (p z : K) (ht : v p<v δ) (hz : v z≤v A) : v (p*z)<v δ*v A := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left hz zero_le).trans_lt (mul_lt_mul_of_pos_right ht hA)
  have hbound (k : K) (hk : v k≤v B) : v (μ*k)≤v A := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left hk zero_le).trans hb
  have hμ₂ : v (μ^2)<v δ := by
    rw [pow_two,map_mul]
    exact (mul_le_mul_of_nonneg_right hp zero_le).trans_lt (mul_lt_of_lt_one_right hpd hm)
  have hXμ : v (X*μ)<v δ := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right hXδ zero_le).trans_lt (mul_lt_of_lt_one_right hpd hm)
  have hX₂ : v (X^2)<v δ := by
    rw [pow_two,map_mul]
    exact (mul_le_mul_of_nonneg_right hXδ zero_le).trans_lt (mul_lt_of_lt_one_right hpd hX)
  have hX₃ : v (16*X^3)<v δ := by
    rw [map_mul,h16,one_mul,show X^3=X^2*X from pow_succ X 2,map_mul]
    exact (mul_le_of_le_one_right zero_le hX.le).trans_lt hX₂
  have h' : v ((2*μ^2*u-X)*(μ*f))<v δ*v A := by
    rw [h]
    apply v.map_add_lt _ (hsmall _ _ hX₃ ha)
    apply v.map_sub_lt
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le hX.le).trans_lt
        (hs.trans_le (mul_le_mul_of_nonneg_right hp zero_le))
    rw [map_mul,h2,one_mul]
    exact v.map_add_lt (v.map_add_lt (hsmall _ _ hμ₂ (hbound _ h₀))
      (hsmall _ _ hXμ (hbound _ h₁))) (hsmall _ _ hX₂ (hbound _ h₂))
  rw [map_mul,hf] at h'
  exact (mul_lt_mul_iff_left₀ hA).mp h'

#print axioms terminal_lift_u

theorem terminal_active_low (μ A B x u a f s c₀ c₁ c₂ : K)
    (h2 : v 2=1) (h8 : v 8=1) (hA : 0<v A)
    (hμ : 0<v μ) (hm : v μ<1) (hx : v x<1) (hu : v (μ*u)<1)
    (ha : v a≤v A) (hf : v f<v A)
    (hs : v (2*μ^2*s-μ*f)<v μ*v A)
    (hb : v μ*v B≤v A) (h₁ : v c₁≤v B) (h₂ : v c₂≤v B)
    (hrow : c₀+x*c₁+x^2*c₂+x^3*(-8*a)+f*u-x*s=0) :
    v (μ*c₀)<v A := by
  have hs' : v (μ*s)<v A := by
    have h' : v (μ*f)<v μ*v A := by rw [map_mul];exact mul_lt_mul_of_pos_left hf hμ
    have h := v.map_add_lt hs h'
    rw [sub_add_cancel,mul_assoc 2,map_mul,h2,one_mul,pow_two,mul_assoc,map_mul] at h
    exact (mul_lt_mul_iff_right₀ hμ).mp h
  have h : μ*c₀= -(x*(μ*c₁)+x^2*(μ*c₂)+x^3*((-8)*μ*a)+f*(μ*u)-x*(μ*s)) := by
    linear_combination μ*hrow
  have low (y t : K) (hy : v y<1) (ht : v t≤v A) : v (y*t)<v A := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left ht zero_le).trans_lt (mul_lt_of_lt_one_left hA hy)
  have bound (z : K) (hz : v z≤v B) : v (μ*z)≤v A := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left hz zero_le).trans hb
  have hx₂ : v (x^2)<1 := by
    rw [pow_two,map_mul]
    exact (mul_le_of_le_one_left zero_le hx.le).trans_lt hx
  have hx₃ : v (x^3)<1 := by
    rw [pow_succ,map_mul]
    exact (mul_le_of_le_one_left zero_le hx₂.le).trans_lt hx
  have h' : v ((-8)*μ*a)≤v A := by
    rw [map_mul,map_mul,v.map_neg,h8,one_mul]
    exact (mul_le_of_le_one_left zero_le hm.le).trans ha
  rw [h,v.map_neg]
  apply v.map_sub_lt _ (low _ _ hx hs'.le)
  apply v.map_add_lt
  · exact v.map_add_lt (v.map_add_lt (low _ _ hx (bound _ h₁))
      (low _ _ hx₂ (bound _ h₂))) (low _ _ hx₃ h')
  rw [map_mul]
  exact (mul_le_of_le_one_right zero_le hu.le).trans_lt hf

#print axioms terminal_active_low



end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

/-! Terminal mixed slot. All bounds are relative to the actual scale
product A B. No valuation of the residual degree enters here. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

theorem terminal_mixed_product (μ δ A B f g s r : K)
    (h2 : v 2=1) (hm : v μ≤v δ) (ha : 0<v A) (hb : 0<v B)
    (hf : v (μ*f)≤v A) 
    (hr : v (μ^2*r)≤v B)
    (ht : v (2*μ^2*s-μ*f)<v μ*v A) (hu : v (2*μ^2*r-μ*g)<v μ*v B)
    (hfg : v ((μ*f)*(μ*g))<v δ*(v A*v B)) :
    v ((μ^2*s)*(μ^2*r))<v δ*(v A*v B) := by
  have h' : (2*μ^2*s)*(2*μ^2*r)=
      (μ*f)*(μ*g)+(2*μ^2*s-μ*f)*(2*μ^2*r)+(μ*f)*(2*μ^2*r-μ*g) := by ring
  have h₁ : v ((2*μ^2*s-μ*f)*(2*μ^2*r))<v δ*(v A*v B) := by
    rw [map_mul,mul_assoc 2 (μ^2) r,map_mul v 2,h2,one_mul,←mul_assoc (v δ)]
    exact (mul_le_mul_of_nonneg_left hr zero_le).trans_lt
      ((mul_lt_mul_of_pos_right ht hb).trans_le
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm zero_le) zero_le))
  have h₂ : v ((μ*f)*(2*μ^2*r-μ*g))<v δ*(v A*v B) := by
    rw [map_mul,mul_left_comm (v δ)]
    exact (mul_le_mul_of_nonneg_right hf zero_le).trans_lt
      (mul_lt_mul_of_pos_left (hu.trans_le (mul_le_mul_of_nonneg_right hm zero_le)) ha)
  have h₃ := v.map_add_lt (v.map_add_lt hfg h₁) h₂
  rw [←h',show (2*μ^2*s)*(2*μ^2*r)=2*(2*((μ^2*s)*(μ^2*r))) by ring,
    map_mul,h2,one_mul,map_mul,h2,one_mul] at h₃
  exact h₃

theorem terminal_high_zero (μ f g h₀ : K) (M N : Γ)
    (h2 : v 2=1) (h3 : v 3=1) (hp : 0<M) (hm : v μ≤M)
    (hD : v μ*v (3*h₀-2*f*g)<N) (hfg : v ((μ*f)*(μ*g))<M*N) :
    v (μ^2*h₀)<M*N := by
  have h₁ : v (μ*(μ*(3*h₀-2*f*g)))<M*N := by
    rw [map_mul,map_mul]
    exact (mul_le_mul_of_nonneg_right hm zero_le).trans_lt (mul_lt_mul_of_pos_left hD hp)
  have h₂ : v (2*((μ*f)*(μ*g)))<M*N := by rw [map_mul,h2,one_mul];exact hfg
  have h := v.map_add_lt h₁ h₂
  rwa [show μ*(μ*(3*h₀-2*f*g))+2*((μ*f)*(μ*g))=3*(μ^2*h₀) by ring,map_mul,h3,one_mul] at h

theorem terminal_eta_small (μ t c δ A B a b s r h l e h₀ : K)
    (h2 : v 2=1) (hμ : μ=c/t^2) (hm : v μ<1)
    (hδ : v μ≤v δ) (hcenter : (v μ)^2*v t=1)
    (ha : v a<1) (hA : 0<v A) (hB : 0<v B)
    (h₁ : v μ*v a≤v A) (h₂ : v μ*v b≤v B)
    (hs : v (μ*s)≤v a) (hh : v h≤v a*v b) (hl : v l≤v a*v b)
    (hx : v (μ^2*h₀)<v δ*(v A*v B))
    (hy : v ((μ^2*s)*(μ^2*r))<v δ*(v A*v B))
    (hrow : 0=h-t*h₀+s*l-c*e+2*s*r) :
    v (μ*e)<v δ*(v A*v B) := by
  let M := v A*v B
  have hp : 0<M := mul_pos hA hB
  have hμ' : 0<v μ := by
    by_contra! hn
    rw [le_antisymm hn zero_le,zero_pow (by decide : 2≠0),zero_mul] at hcenter
    exact zero_ne_one hcenter
  have bound (z : K) (h : v z≤v a*v b) : v (μ^2*z)≤M := by
    rw [map_mul,map_pow,pow_two]
    apply (mul_le_mul_of_nonneg_left h zero_le).trans
    rw [mul_mul_mul_comm]
    exact mul_le_mul h₁ h₂ zero_le zero_le
  have little (x y : K) (h₀' : v x<v δ) (h₁' : v y≤M) : v (x*y)<v δ*M := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left h₁' zero_le).trans_lt (mul_lt_mul_of_pos_right h₀' hp)
  have hμ2 : v (μ^2)<v δ := by
    rw [map_pow,pow_two]
    exact (mul_lt_of_lt_one_left hμ' hm).trans_le hδ
  have hs' : v (μ^2*s)<v δ := by
    rw [pow_two,mul_assoc,map_mul]
    exact (mul_lt_of_lt_one_right hμ' (hs.trans_lt ha)).trans_le hδ
  have ht' : v ((μ^2*t)*(μ^2*h₀))<v δ*M := by
    rw [map_mul,map_mul,map_pow,hcenter,one_mul]
    exact hx
  have hsr : v (2*((μ^2*s)*(μ^2*r)))<v δ*M := by
    rw [map_mul,h2,one_mul]
    exact hy
  have h : (μ^2*t)^2*(μ*e)=μ^2*(μ^2*h)-(μ^2*t)*(μ^2*h₀)+(μ^2*s)*(μ^2*l)+
      2*((μ^2*s)*(μ^2*r)) := by
    have ht₀ : t≠0 := by
      intro ht
      rw [ht,map_zero,mul_zero] at hcenter
      exact zero_ne_one hcenter
    have hc : μ*t^2=c := (eq_div_iff (pow_ne_zero 2 ht₀)).mp hμ
    linear_combination μ^4*hrow+μ^4*e*hc
  have h' := v.map_add_lt (v.map_add_lt (v.map_sub_lt
    (little _ _ hμ2 (bound _ hh)) ht') (little _ _ hs' (bound _ hl))) hsr
  rwa [←h,map_mul,map_pow,map_mul,map_pow,hcenter,one_pow,one_mul] at h'

#print axioms terminal_mixed_product
#print axioms terminal_high_zero
#print axioms terminal_eta_small

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
