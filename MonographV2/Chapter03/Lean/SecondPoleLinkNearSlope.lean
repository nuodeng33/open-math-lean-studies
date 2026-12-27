import SecondPoleLinkNear

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

theorem near_contradiction (x H J K : F) (M : Γ)
    (h₂ : v 2=1) (h₄ : v 4=1) (h₆ : v 6=1) (h₈ : v 8=1)
    (h : v H<M) (hj : v J=M) (hk : v K≤M)
    (h0 : H*x^2=6*K+6*x*J) (h7 : v (2*(x*H)-4*J)<M) : False := by
  by_cases hx : v x≤1
  · have he : v (2*(x*H))<M := by
      rw [map_mul,h₂,one_mul,map_mul]
      exact (mul_le_of_le_one_left zero_le hx).trans_lt h
    have hu := v.map_sub_lt he h7
    rw [sub_sub_cancel,map_mul,h₄,one_mul,hj] at hu
    exact hu.false
  have hp := lt_of_not_ge hx
  have hn : 0<M := zero_le.trans_lt h
  have hη : v (x*H-6*J)<M := by
    apply (mul_lt_mul_iff_right₀ (zero_lt_one.trans hp)).mp
    rw [←map_mul,show x*(x*H-6*J)=6*K by linear_combination h0,map_mul,h₆,one_mul]
    exact hk.trans_lt (lt_mul_of_one_lt_left hn hp)
  have he : v (2*(x*H-6*J))<M := by rw [map_mul,h₂,one_mul];exact hη
  have hh := v.map_sub_lt h7 he
  rw [show 2*(x*H)-4*J-2*(x*H-6*J)=8*J by ring,map_mul,h₈,one_mul,hj] at hh
  exact hh.false

theorem near_opposite (s r : F) (A B : Γ) (hs : v s≤A) (hr : v r≤B)
    (h : v s*v r<A*B) : v s<A ∨ v r<B := by
  rcases hs.eq_or_lt with hs|hs
  · right
    exact hr.lt_of_ne fun he => h.ne (by rw [hs,he])
  exact Or.inl hs

theorem near_alpha (a s : F) (A : Γ)
    (h3 : v 3=1) (h8 : v 8=1)
    (ha : v a<A) (h : v (8*a+3*s)<A) : v s<A := by
  have h' : v (8*a)<A := by rw [map_mul,h8,one_mul];exact ha
  have hu := v.map_sub_lt h h'
  rwa [add_sub_cancel_left,map_mul,h3,one_mul] at hu

/-- The neutralized slope is strictly smaller than the product of the scales
once the tagged constant column has disappeared. -/
theorem near_slope_small (a b z w y J X Y c₁ c₂ : F) (A B : Γ)
    (h4 : v 4=1) (h512 : v 512=1) (h1280 : v 1280=1) (h140 : v 140=1)
    (hA : A<1) (hB : 1≤B) (ha : v a≤A) (hb : v b≤B)
    (hz : v z≤A) (hw : v w=1) (hy : v y=1) (hx : v X≤1) (hY : v Y≤1)
    (hab : v a*v b<A*B) (hz' : v z<A*B)
    (h : 512*(J+a*c₂+b*z*c₁)=4*a*b*X+z*Y+1280*a^3*w-140*b*z^3*y^3) :
    v (J+a*c₂+b*z*c₁)<A*B := by
  have hp := zero_le.trans_lt hab
  have hpa : 0<A := pos_of_mul_pos_left hp zero_le
  have hpb := zero_lt_one.trans_le hB
  have hpow (u : F) (hu : v u≤A) : v (u^3)<A := by
    rw [map_pow,pow_succ,pow_two]
    exact (mul_le_of_le_one_right zero_le (hu.trans hA.le)).trans_lt
      ((mul_le_mul_of_nonneg_right hu zero_le).trans_lt
        (mul_lt_of_lt_one_right hpa (hu.trans_lt hA)))
  have h₁ : v (4*a*b*X)<A*B := by
    rw [map_mul,map_mul,map_mul,h4,one_mul]
    exact (mul_le_of_le_one_right zero_le hx).trans_lt hab
  have h₂ : v (z*Y)<A*B := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le hY).trans_lt hz'
  have h₃ : v (1280*a^3*w)<A*B := by
    rw [map_mul,map_mul,h1280,hw,one_mul,mul_one]
    exact (hpow _ ha).trans_le (le_mul_of_one_le_right zero_le hB)
  have h₄ : v (140*b*z^3*y^3)<A*B := by
    rw [map_mul,map_mul,map_mul,h140,map_pow v y,hy,one_pow,mul_one,one_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left hb zero_le).trans_lt (mul_lt_mul_of_pos_right (hpow _ hz) hpb)
  have h' := v.map_sub_lt (v.map_add_lt (v.map_add_lt h₁ h₂) h₃) h₄
  rwa [←h,map_mul,h512,one_mul] at h'

#print axioms near_contradiction
#print axioms near_opposite
#print axioms near_alpha
#print axioms near_slope_small

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

