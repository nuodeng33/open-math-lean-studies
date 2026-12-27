import SecondPoleLinkFarHeads

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

/-- The two pure leading coefficients can be used before reducing u/x³.
The error terms combine to 3072ab. -/
theorem far_product (a b f g x H J k δ : F) (A B : Γ)
    (h2 : v 2=1) (h6 : v 6=1) (h8 : v 8=1) (hN : v 3072=1)
    (ha : v a≤A) (hb : v b≤B)
    (hx : 1<v x) (hδ : v δ=1)
    (hη : v (x*H)<A*B) (hj : v (δ*H-6*J)<A*B) (hf : v (8*δ*a+2*f)<A)
    (hA : v (-8*a+f*k)<A) (hB : v (-8*b+g*k)<B)
    (hC : v (1920*a*b-8*H+(24*J+72*(a*g+b*f)-12*(x*H))*k)<A*B) :
    v (a*b)<A*B := by
  by_contra! he
  have hm := zero_le.trans_lt hη
  have hp := pos_of_mul_pos_left hm zero_le
  have hq := pos_of_mul_pos_right hm zero_le
  have hH : v H<A*B := by
    rw [map_mul] at hη
    exact (le_mul_of_one_le_left zero_le hx.le).trans_lt hη
  have hJ : v J<A*B := by
    have h : v (δ*H)<A*B := by rw [map_mul,hδ,one_mul];exact hH
    have h' := v.map_sub_lt h hj
    rwa [sub_sub_cancel,map_mul,h6,one_mul] at h'
  have h₀ : v a=A := ha.eq_or_lt.resolve_right (by
    intro h
    rw [map_mul] at he
    exact he.not_gt ((mul_le_mul_of_nonneg_left hb zero_le).trans_lt (mul_lt_mul_of_pos_right h hq)))
  have h₁ : A≤v f := by
    by_contra! h
    have h' : v (2*f)<A := by rw [map_mul,h2,one_mul];exact h
    have h'' := v.map_sub_lt hf h'
    rw [add_sub_cancel_right,map_mul,map_mul,h8,hδ,h₀,one_mul,one_mul] at h''
    exact h''.false
  have hk : v k≤1 := by
    have h' : v (-8*a)≤A := by rw [map_mul,v.map_neg,h8,one_mul];exact ha
    have h'' := v.map_sub_le hA.le h'
    rw [add_sub_cancel_left,map_mul] at h''
    exact (mul_le_mul_iff_right₀ hp).mp
      ((mul_le_mul_of_nonneg_right h₁ zero_le).trans (h''.trans (mul_one A).ge))
  have small (n : ℕ) (u : F) (hu : v u<A*B) : v ((n:F)*u)<A*B := by
    rw [map_mul];exact (mul_le_of_le_one_left zero_le (smallNumber v n)).trans_lt hu
  have h₂ : v ((24*J-12*(x*H))*k)<A*B := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le hk).trans_lt (v.map_sub_lt (small 24 _ hJ) (small 12 _ hη))
  have h₃ : v (a*(-8*b+g*k)+b*(-8*a+f*k))<A*B := by
    apply v.map_add_lt
    · rw [map_mul]
      exact (mul_le_mul_of_nonneg_right ha zero_le).trans_lt (mul_lt_mul_of_pos_left hB hp)
    rw [map_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left hb zero_le).trans_lt (mul_lt_mul_of_pos_right hA hq)
  have h := v.map_sub_lt (v.map_sub_lt (v.map_add_lt hC (small 8 _ hH)) h₂) (small 72 _ h₃)
  simp only [Nat.cast_ofNat] at h
  rw [show 1920*a*b-8*H+(24*J+72*(a*g+b*f)-12*(x*H))*k+8*H-
      (24*J-12*(x*H))*k-72*(a*(-8*b+g*k)+b*(-8*a+f*k))=3072*(a*b) by ring,
      map_mul,hN,one_mul] at h
  exact he.not_gt h

theorem far_constant (x δ a b H J K : F) (M : Γ)
    (h6 : v 6=1) (hx : v x≤1) (hδ : v δ≤1)
    (hη : v (x*H)<M) (hj : v (δ*H-6*J)<M)
    (hk : v (δ*(J-64*δ*a*b)+K)<M)
    (h : H*x^2=6*K+6*x*J) :
    v K<M ∧ v (δ*(δ*H-384*δ*a*b))<M := by
  have h₁ : v (x*(δ*H-6*J))<M := by
    rw [map_mul];exact (mul_le_of_le_one_left zero_le hx).trans_lt hj
  have h₂ : v ((x-δ)*(x*H))<M := by
    rw [map_mul];exact (mul_le_of_le_one_left zero_le (v.map_sub_le hx hδ)).trans_lt hη
  have h₃ := v.map_add_lt h₁ h₂
  rw [show x*(δ*H-6*J)+(x-δ)*(x*H)=6*K by linear_combination h,map_mul,h6,one_mul] at h₃
  have hu := v.map_sub_lt hk h₃
  rw [add_sub_cancel_right] at hu
  have h₄ : v (6*(δ*(J-64*δ*a*b)))<M := by rw [map_mul,h6,one_mul];exact hu
  have h₅ : v (δ*(δ*H-6*J))<M := by
    rw [map_mul];exact (mul_le_of_le_one_left zero_le hδ).trans_lt hj
  have h₆ := v.map_add_lt h₄ h₅
  rw [show 6*(δ*(J-64*δ*a*b))+δ*(δ*H-6*J)=δ*(δ*H-384*δ*a*b) by ring] at h₆
  exact ⟨h₃,h₆⟩

#print axioms far_product
#print axioms far_constant
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
