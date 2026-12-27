import SecondPoleLinkDeepRatio
import SecondPoleLinkDeepStrong

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1500000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

theorem deep_low (t c O L D P K₀ f E : K) (M : Γ)
    (ht : 1<v t) (hc : v t^2<v c)
    (ho : v O≤M) (hl : v L≤M) (hd : v D≤M)
    (he : v E≤v (t^2/c)*M)
    (h : 0=O+t*L+t^2*D+t^3*K₀-c*P-2*c*t*f+c*E) :
    v (P+2*t*f-t*(t^2/c)*K₀)≤v (t^2/c)*M := by
  have hcp := (pow_pos (zero_lt_one.trans ht) 2).trans hc
  have hc0 := (_root_.map_ne_zero v).mp hcp.ne'
  have h₀ : v O≤v t^2*M := ho.trans (le_mul_of_one_le_left zero_le (one_le_pow₀ ht.le))
  have h₁ : v (t*L)≤v t^2*M := by
    rw [map_mul,pow_two]
    exact mul_le_mul (le_mul_of_one_le_right zero_le ht.le) hl zero_le zero_le
  have h₂ : v (t^2*D)≤v t^2*M := by rw [map_mul,map_pow];exact mul_le_mul_of_nonneg_left hd zero_le
  have h₃ : v (c*E)≤v t^2*M := by
    rw [map_mul]
    refine (mul_le_mul_of_nonneg_left he zero_le).trans ?_
    rw [←mul_assoc,map_div₀,map_pow,mul_div_cancel₀ _ hcp.ne']
  have hh := v.map_add_le (v.map_add_le (v.map_add_le h₀ h₁) h₂) h₃
  rw [show O+t*L+t^2*D+c*E=c*(P+2*t*f-t*(t^2/c)*K₀) by
    linear_combination (norm := (field_simp;ring)) -h,map_mul] at hh
  rw [map_div₀,map_pow,div_mul_eq_mul_div,le_div_iff₀ hcp,mul_comm _ (v c)]
  exact hh

theorem deep_difference (t δ P K₀ f u : K) (M : Γ)
    (ht : 1<v t) (hd : 0<v δ) (hm : 0<M)
    (hlow : v (P+2*t*f-t*δ*K₀)≤v δ*M)
    (hhigh : v (P+u*f)≤v δ*M) :
    v ((u-2*t)*f+t*δ*K₀)<v (t*δ)*M := by
  have he := v.map_sub_le hhigh hlow
  rw [show P+u*f-(P+2*t*f-t*δ*K₀)=(u-2*t)*f+t*δ*K₀ by ring] at he
  rw [map_mul,mul_assoc (v t)]
  exact he.trans_lt (lt_mul_of_one_lt_left (mul_pos hd hm) ht)

theorem deep_high (x δ u P A B C f s : K) (M : Γ)
    (hx : v x≤v δ) (hd : v δ≤1)
    (ha : v A≤M) (hb : v B≤M) (hc : v C≤M) (hs : v s≤M)
    (h : P+x*A+x^2*B+x^3*C+f*u-x*s=0) :
    v (P+u*f)≤v δ*M := by
  have aux (z : K) (hz : v z≤M) : v (x*z)≤M := by
    rw [map_mul];exact (mul_le_of_le_one_left zero_le (hx.trans hd)).trans hz
  rw [show P+u*f=x*(s-A-x*(B+x*C)) by linear_combination h,map_mul]
  exact mul_le_mul hx (v.map_sub_le (v.map_sub_le hs ha) (aux _ (v.map_add_le hb (aux C hc))))
    zero_le zero_le

#print axioms deep_low
#print axioms deep_difference
#print axioms deep_high

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
