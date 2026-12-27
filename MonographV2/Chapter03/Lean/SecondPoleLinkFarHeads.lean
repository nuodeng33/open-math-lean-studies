import SecondPoleLinkFarBounds
import SecondPoleLinkTenEstimate

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB OrderedB AffineB
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000


variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

/-- Uniform truncation of the seventh and tenth equations at and above
the square threshold. The only coefficient involving the large constant
that is discarded is a strictly small coefficient. -/
theorem far_weight (t c O L D P H E : F) (M : Γ)
    (ht : 1<v t) (hc : v t^2≤v c) (hm : 0<M)
    (ho : v O≤M) (hl : v L≤M) (hd : v D<M) (hp : v P<M)
    (h : 0=O+t*L+t^2*(H+D)+c*(E+P)) : v (t^2/c*H+E)<M := by
  have htp := zero_lt_one.trans ht
  have htc := (show v t<v t^2 by rw [pow_two];exact lt_mul_of_one_lt_left htp ht).trans_le hc
  have hcp := zero_lt_one.trans (ht.trans htc)
  have hc0 := (_root_.map_ne_zero v).mp hcp.ne'
  have h₁ : v O<v c*M := ho.trans_lt (lt_mul_of_one_lt_left hm (ht.trans htc))
  have h₂ : v (t*L)<v c*M := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left hl zero_le).trans_lt (mul_lt_mul_of_pos_right htc hm)
  have h₃ : v (t^2*D)<v c*M := by
    rw [map_mul,map_pow]
    exact (mul_le_mul_of_nonneg_right hc zero_le).trans_lt (mul_lt_mul_of_pos_left hd hcp)
  have h₄ : v (c*P)<v c*M := by rw [map_mul];exact mul_lt_mul_of_pos_left hp hcp
  have hh := v.map_add_lt (v.map_add_lt (v.map_add_lt h₁ h₂) h₃) h₄
  have he : O+t*L+t^2*D+c*P= -(c*(t^2/c*H+E)) := by
    linear_combination (norm := (field_simp;ring)) -h
  rw [he,v.map_neg,map_mul] at hh
  exact (mul_lt_mul_iff_right₀ hcp).mp hh

theorem far_seven (t c f g a b r s eta j h O L Q E : F) (A B : Γ)
    (ht : 1<v t) (hc : v t^2≤v c) (hm : 0<A*B)
    (hf : v f≤A) (hg : v g≤B) (ha : v a≤A) (hb : v b≤B)
    (hs : v s≤A) (hr : v r≤B)
    (hs' : v (2*s-f)<A) (hr' : v (2*r-g)<B)
    (hη : v eta<A*B) (ho : v O≤A*B) (hl : v L≤A*B) (hq : v Q≤A*B)
    (he : v E≤1) (h4 : v 4=1)
    (hrow : 0=t^2*(6*eta-4*j-24*(a*g+b*f)-16*(a*r+b*s)-
        8*(t/c)*(f*r+g*s))-4*c*h+c*eta*E+O+t*L+t^2*(t/c)^2*Q) :
    v (t^2/c*(j+8*(a*g+b*f))+h)<A*B := by
  have htp := zero_lt_one.trans ht
  have htc := (show v t<v t^2 by rw [pow_two];exact lt_mul_of_one_lt_left htp ht).trans_le hc
  have hπ : v (t/c)<1 := by
    rw [map_div₀];exact (div_lt_one₀ (zero_lt_one.trans (ht.trans htc))).mpr htc
  have h₁ : v (a*(2*r-g)+b*(2*s-f))<A*B := by
    apply v.map_add_lt
    · rw [map_mul]
      exact (mul_le_mul_of_nonneg_right ha zero_le).trans_lt
        (mul_lt_mul_of_pos_left hr' (pos_of_mul_pos_left hm zero_le))
    rw [map_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left hb zero_le).trans_lt
      (mul_lt_mul_of_pos_right hs' (pos_of_mul_pos_right hm zero_le))
  have h₂ : v (t/c*(f*r+g*s))<A*B := by
    rw [map_mul]
    refine (mul_le_mul_of_nonneg_left ?_ zero_le).trans_lt (mul_lt_of_lt_one_left hm hπ)
    apply v.map_add_le
    · rw [map_mul];exact mul_le_mul hf hr zero_le zero_le
    rw [map_mul,mul_comm];exact mul_le_mul hs hg zero_le zero_le
  have h₃ : v ((t/c)^2*Q)<A*B := by
    rw [map_mul,map_pow,pow_two]
    exact (mul_le_mul_of_nonneg_left hq zero_le).trans_lt
      (mul_lt_of_lt_one_left hm ((mul_le_of_le_one_left zero_le hπ.le).trans_lt hπ))
  let D := 6*eta-8*(a*(2*r-g)+b*(2*s-f))-8*(t/c*(f*r+g*s))+(t/c)^2*Q
  have num (n : ℕ) (x : F) (hx : v x<A*B) : v ((n:F)*x)<A*B := by
    rw [map_mul];exact (mul_le_of_le_one_left zero_le (smallNumber v n)).trans_lt hx
  have hd : v D<A*B := v.map_add_lt (v.map_sub_lt
    (v.map_sub_lt (num 6 _ hη) (num 8 _ h₁)) (num 8 _ h₂)) h₃
  have hp : v (eta*E)<A*B := by
    rw [map_mul];exact (mul_le_of_le_one_right zero_le he).trans_lt hη
  have h₄ := far_weight v t c O L D (eta*E) (-4*(j+8*(a*g+b*f))) (-4*h) _
    ht hc hm ho hl hd hp (by unfold D;linear_combination hrow)
  rw [show t^2/c*(-4*(j+8*(a*g+b*f)))+ -4*h= -4*(t^2/c*(j+8*(a*g+b*f))+h) by ring,
    map_mul,v.map_neg,h4,one_mul] at h₄
  exact h₄

theorem far_ten (t c Z D J P C O L Q : F) (M : Γ)
    (ht : 1<v t) (hc : v t^2≤v c) (hm : 0<M)
    (ho : v O≤M) (hl : v L≤M) (hq : v Q≤M)
    (hd : v D<M) (hp : v P<M) (hC : v C≤M)
    (hrow : 0=t^3*(Z+D)+c*t*(J+P)+c*C+O+t*L+t^2*Q) :
    v (t^2/c*Z+J)<M := by
  have ht0 := (_root_.map_ne_zero v).mp (zero_lt_one.trans ht).ne'
  have aux (x : F) (hx : v x≤M) : v (x/t)<M := by
    rw [map_div₀,div_lt_iff₀ (zero_lt_one.trans ht)]
    exact hx.trans_lt (lt_mul_of_one_lt_right hm ht)
  refine far_weight v t c (O/t+L) Q D (P+C/t) Z J M ht hc hm
    (v.map_add_le (aux O ho).le hl) hq hd (v.map_add_lt hp (aux C hC)) ?_
  apply mul_left_cancel₀ ht0
  linear_combination (norm := (field_simp;ring)) hrow

#print axioms far_ten
#print axioms far_weight
#print axioms far_seven
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
