import SecondPoleLinkTenQuadratic
import SecondPoleLinkTenLimit

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

theorem smallNumber (n : ℕ) : v (n:K)≤1 := by
  induction n with
  | zero => rw [Nat.cast_zero,map_zero];exact zero_le
  | succ n ih => rw [Nat.cast_succ];exact v.map_add_le ih (map_one _).le

/-- Both extra displacement coefficients, before multiplying by the
opposite direction and dividing by t. Here A and B are upper bounds
for the original unscaled directions and a and b are their new scales. -/
theorem ten_linear_small (μ A B a b X Y C G H I n : K)
    (hu : v μ<1) (ha : 0<v a) (hb : 0<v b) (hB : 1≤v B)
    (h₁ : v μ*v A≤v a) (h₂ : v μ*v B≤v b)
    (hx : v X≤v A) (hx' : v X<1) (hy : v Y≤v B)
    (hg : v G≤v A) (hg' : v G<1) (hh : v H≤v B)
    (hc : v C≤1) (hi : v I≤1) (hn : v n≤1)
    (hα : v (2*G-X)≤v a) (hβ : v (2*H-Y)≤v b) :
    v μ*v (6*(2*G-X)*(I-C)+X^2*(55*X+120*G)+G^2*(81*X+14*G)) < v a ∧
    v μ*v (tenY X Y C G H I n) < v b := by
  have nm (k : ℕ) (x : K) : v ((k:K)*x)≤v x := by
    rw [map_mul]
    exact mul_le_of_le_one_left zero_le (smallNumber v k)
  have s (m j : Γ) (x y z : K) (hm : 0<m) (h : v μ*j≤m)
      (hxy : v x<1) (hz : v y≤j) (he : z=x*y) : v (μ*z)<m := by
    rw [he,map_mul,map_mul,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hz zero_le).trans h)
      zero_le).trans_lt (mul_lt_of_lt_one_left hm hxy)
  have l (m : Γ) (t : K) (hm : 0<m) (h : v t≤m) : v (μ*(6*t*(I-C)))<m := by
    rw [map_mul,map_mul]
    have h' : v (6*t)*v (I-C)≤m := (mul_le_of_le_one_right zero_le (v.map_sub_le hi hc)).trans
      ((nm 6 t).trans h)
    exact (mul_le_mul_of_nonneg_left h' zero_le).trans_lt (mul_lt_of_lt_one_left hm hu)
  have xx : v (X^2)<1 := by rw [pow_two,map_mul];exact (mul_le_of_le_one_left zero_le hx'.le).trans_lt hx'
  have xg : v (X*G)<1 := by rw [map_mul];exact (mul_le_of_le_one_left zero_le hx'.le).trans_lt hg'
  have gg : v (G^2)<1 := by rw [pow_two,map_mul];exact (mul_le_of_le_one_left zero_le hg'.le).trans_lt hg'
  have xb (k j : ℕ) : v ((k:K)*X+j*G)≤v A :=
    v.map_add_le ((nm k X).trans hx) ((nm j G).trans hg)
  have yb (k j : ℕ) : v ((k:K)*Y+j*H)≤v B :=
    v.map_add_le ((nm k Y).trans hy) ((nm j H).trans hh)
  have sm : v (27*X+18*G)<1 :=
    v.map_add_lt ((nm 27 X).trans_lt hx') ((nm 18 G).trans_lt hg')
  constructor
  · rw [←map_mul,mul_add,mul_add μ]
    exact v.map_add_lt (v.map_add_lt (l _ _ ha hα)
      (s _ _ _ _ _ ha h₁ xx (xb 55 120) rfl)) (s _ _ _ _ _ ha h₁ gg (xb 81 14) rfl)
  rw [←map_mul,tenY,mul_sub,mul_add μ,mul_add μ,mul_add μ]
  exact v.map_sub_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (l _ _ hb hβ)
    (s _ _ _ _ _ hb h₂ xx (yb 219 162) rfl)) (s _ _ _ _ _ hb h₂ xg (yb 306 198) rfl))
    (s _ _ _ _ _ hb h₂ gg (yb 105 50) rfl)) (s _ _ _ _ _ hb h₂ sm (hn.trans hB) rfl)

/-- The constant term of tenBase. Its last summand contains a
strictly small pure coefficient; all others carry at most one
direction denominator. -/
theorem ten_base_small (μ A B a b α β f g e j top I G H L₁ L₂ L₄ z : K)
    (hu : v μ<1) (ha : 0<v a) (hb : 0<v b)
    (h₁ : v μ*v A≤v a) (h₂ : v μ*v B≤v b)
    (hα : v α≤v a) (hβ : v β≤v b) (hf : v f≤v A) (hg : v g≤v B)
    (he : v μ*v e≤v a*v b) (hj : v μ*v j≤v a*v b)
    (htop : v top≤v a*v b)
    (hi : v I≤1) (hG : v G≤v A) (hG' : v G<1) (hH : v H≤v B)
    (hl1 : v L₁≤v B) (hl2 : v L₂≤v A) (hl4 : v L₄≤1)
    (hz : v z≤v A*v B) :
    (v μ)^2*v (I*(-4*j+12*e-3*(α*g+β*f))-3*(α*L₁+β*L₂)+
      L₄*(top+3*(α*H+β*G))+G*z) < v a*v b := by
  let M := v a*v b
  have hm : 0<M := mul_pos ha hb
  have num (k : ℕ) (x : K) (hx : v (μ*x) ≤ M) : v (μ*((k:K)*x)) ≤ M := by
    rw [mul_left_comm,map_mul]
    exact (mul_le_of_le_one_left zero_le (smallNumber v k)).trans hx
  have pair (x y : K) (hx : v x≤v B) (hy : v y≤v A) : v (μ*(α*x+β*y))≤M := by
    rw [mul_add]
    apply v.map_add_le
    · rw [mul_left_comm,map_mul,map_mul]
      exact mul_le_mul hα ((mul_le_mul_of_nonneg_left hx zero_le).trans h₂) zero_le zero_le
    rw [mul_left_comm,map_mul,map_mul,mul_comm]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left hy zero_le).trans h₁) hβ zero_le zero_le
  have h₀ : v (μ*(I*(-4*j+12*e-3*(α*g+β*f))-3*(α*L₁+β*L₂)+
      L₄*(top+3*(α*H+β*G)))) ≤ M := by
    rw [mul_add μ,mul_sub μ]
    apply v.map_add_le
    · apply v.map_sub_le
      · rw [mul_left_comm,map_mul]
        refine (mul_le_of_le_one_left zero_le hi).trans ?_
        rw [mul_sub μ,mul_add μ,neg_mul,mul_neg μ]
        exact v.map_sub_le (v.map_add_le (by rw [v.map_neg];exact num 4 j (by rw [map_mul];exact hj))
          (num 12 e (by rw [map_mul];exact he))) (num 3 _ (pair g f hg hf))
      exact num 3 _ (pair L₁ L₂ hl1 hl2)
    rw [mul_left_comm,map_mul]
    refine (mul_le_of_le_one_left zero_le hl4).trans ?_
    rw [mul_add μ]
    exact v.map_add_le (by rw [map_mul];exact (mul_le_of_le_one_left zero_le hu.le).trans htop)
      (num 3 _ (pair H G hH hG))
  have hGz : v (μ^2*(G*z)) < M := by
    rw [mul_left_comm,map_mul,map_mul,map_pow,pow_two]
    have h : v μ*v μ*v z≤M := by
      apply (mul_le_mul_of_nonneg_left hz zero_le).trans
      rw [mul_mul_mul_comm]
      exact mul_le_mul h₁ h₂ zero_le zero_le
    exact (mul_le_mul_of_nonneg_left h zero_le).trans_lt (mul_lt_of_lt_one_left hm hG')
  rw [←map_pow,←map_mul,mul_add]
  apply v.map_add_lt _ hGz
  rw [pow_two,mul_assoc,map_mul]
  exact (mul_le_mul_of_nonneg_left h₀ zero_le).trans_lt (mul_lt_of_lt_one_left hm hu)

#print axioms ten_base_small

#print axioms smallNumber
#print axioms ten_linear_small

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

/-- Remove exactly the terms proved small in the mixed third coefficient.
All quantities are in the original field; the two independent scales are
not required to coincide, even up to units. -/
theorem ten_remainder (π σ μ A B a b x y f g s r n e j c₁ c₂ O L D E Q Z R S : F)
    (hπ : v π≤v μ) (hσ : v σ≤v μ) (hm : v μ<1)
    (ha : 0<v A) (hb : 0<v B)
    (ha' : v μ*v a≤v A) (hb' : v μ*v b≤v B)
    (hs : v s≤v a) (hr : v r≤v b)
    (hO : v O≤v a*v b) (hL : v L≤v a*v b) (hE : v E≤v a*v b) (hQ : v Q≤v a*v b)
    (hD : (v μ)^2*v D<v A*v B)
    (hR : v μ*v (3*R+16*f-8*c₁)<v A)
    (hS : v μ*v (3*S+16*g-8*c₂)<v B)
    (hZ : 3*Z=8*n-192*x*y)
    (hrow : 0=(π*σ)^3*O+(π*σ)^2*L+(π*σ)*(D+π*E)-(π*σ)*σ*Q+
      (Z-9*π*(8*x*r+8*y*s)-32*π^2*s*r)+
      σ*(-8*(2*j)+16*e-6*(8*x*g+8*y*f))+
      2*(π*σ)*(R*r+S*s)) :
    v (tenLeading π σ x y f g s r n e j c₁ c₂)<v A*v B := by
  let w := π*σ
  let U := 3*R+16*f-8*c₁
  let W := 3*S+16*g-8*c₂
  let u := w^3*O+w^2*L+w*(D+π*E)-w*σ*Q
  have h : tenLeading π σ x y f g s r n e j c₁ c₂ = -(3*u+2*w*(U*r+W*s)) := by
    unfold tenLeading u U W w
    linear_combination -3*hrow-hZ
  let M := v A*v B
  have hM : 0<M := mul_pos ha hb
  have hw : v w≤(v μ)^2 := by
    rw [pow_two,show w=π*σ from rfl,map_mul]
    exact mul_le_mul hπ hσ zero_le zero_le
  have hlo : v w<1 := hw.trans_lt (by
    rw [pow_two]
    exact (mul_le_of_le_one_left zero_le hm.le).trans_lt hm)
  have hk : v w*(v a*v b)≤M := by
    apply (mul_le_mul_of_nonneg_right hw zero_le).trans
    rw [pow_two,mul_mul_mul_comm]
    exact mul_le_mul ha' hb' zero_le zero_le
  have err (p z : F) (hp : v p<1) (hz : v z≤v a*v b) : v (p*(w*z))<M := by
    rw [map_mul,map_mul]
    have hz' := (mul_le_mul_of_nonneg_left hz zero_le).trans hk
    exact (mul_le_mul_of_nonneg_left hz' zero_le).trans_lt (mul_lt_of_lt_one_left hM hp)
  have hu : v u<M := by
    unfold u
    apply v.map_sub_lt
    · apply v.map_add_lt
      · apply v.map_add_lt
        · rw [show w^3*O=w^2*(w*O) by ring]
          apply err _ _ _ hO
          rw [pow_two,map_mul]
          exact (mul_le_of_le_one_left zero_le hlo.le).trans_lt hlo
        rw [pow_two,mul_assoc]
        exact err _ _ hlo hL
      rw [mul_add]
      apply v.map_add_lt
      · rw [map_mul]
        exact (mul_le_mul_of_nonneg_right hw zero_le).trans_lt hD
      rw [mul_left_comm]
      exact err _ _ (hπ.trans_lt hm) hE
    rw [mul_comm w σ,mul_assoc]
    exact err _ _ (hσ.trans_lt hm) hQ
  have hv : v (w*(U*r+W*s))<M := by
    rw [mul_add]
    apply v.map_add_lt
    · rw [map_mul,map_mul v U r]
      apply (mul_le_mul_of_nonneg_right hw zero_le).trans_lt
      rw [pow_two,mul_mul_mul_comm]
      have r' := (mul_le_mul_of_nonneg_left hr zero_le).trans hb'
      exact (mul_le_mul_of_nonneg_left r' zero_le).trans_lt (mul_lt_mul_of_pos_right hR hb)
    rw [map_mul,map_mul v W s]
    apply (mul_le_mul_of_nonneg_right hw zero_le).trans_lt
    rw [pow_two,mul_mul_mul_comm,mul_comm]
    have s' := (mul_le_mul_of_nonneg_left hs zero_le).trans ha'
    exact (mul_le_mul_of_nonneg_right s' zero_le).trans_lt (mul_lt_mul_of_pos_left hS ha)
  rw [h,v.map_neg,mul_assoc 2 w]
  apply v.map_add_lt
  · rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (smallNumber v 3)).trans_lt hu
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le (smallNumber v 2)).trans_lt hv

#print axioms ten_remainder

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
