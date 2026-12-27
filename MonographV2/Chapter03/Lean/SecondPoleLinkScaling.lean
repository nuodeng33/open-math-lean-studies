import SecondPoleLinkBase
import SecondPoleLinkMiddleRange

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1000000

variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

/-- For a quartic pole below the constant pole, the quadratic equation in s
has a strict first-order remainder. No lower bound on |s| is used. -/
theorem fifth_tight (s t c f h₀ h₁ e w A : F)
    (h2 : v 2=1) (hA : A≠0) (ha : v A ≤ 1)
    (ht : 1 < v t) (hc : v t < v c) (hs : v s ≤ v t)
    (hf : v f ≤ v A) (h0 : v h₀ ≤ v A) (h1 : v h₁ ≤ v A)
    (he : v e ≤ 1) (hw : v w ≤ v A)
    (hr : 2*c*s-t^2*f+h₀+t*h₁-s*e-s^2*w=0) :
    v (c/t^2*s) ≤ v A ∧ v (2*(c/t^2)*s-f)<v A := by
  have ht0 := zero_lt_one.trans ht
  have ha0 := pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr hA)
  have hc1 := ht.trans hc
  have htmp : v t < (v t)^2 := by
    rw [pow_two]
    exact lt_mul_of_one_lt_left ht0 ht
  have hpos := mul_pos (pow_pos ht0 2) ha0
  have hconst : v h₀ < (v t)^2*v A :=
    h0.trans_lt (lt_mul_of_one_lt_left ha0 (ht.trans htmp))
  have hlin : v (t*h₁) < (v t)^2*v A := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left h1 zero_le).trans_lt
      (mul_lt_mul_of_pos_right htmp ha0)
  have hsec : v (s^2*w) ≤ (v t)^2*v A := by
    rw [map_mul,map_pow]
    exact mul_le_mul (pow_le_pow_left₀ zero_le hs 2) hw zero_le zero_le
  have hS : v c*v s ≤ (v t)^2*v A := by
    by_contra! hbad
    have hsp : 0 < v s := by
      by_contra! hz
      rw [le_antisymm hz zero_le,mul_zero] at hbad
      exact hpos.not_ge hbad.le
    have hh : v (s*e) < v c*v s := by
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le he).trans_lt (lt_mul_of_one_lt_left hsp hc1)
    have hlead : v (t^2*f)<v c*v s := by
      rw [map_mul,map_pow]
      exact (mul_le_mul_of_nonneg_left hf zero_le).trans_lt hbad
    have hu : v (2*c*s) < v c*v s := by
      rw [show 2*c*s=t^2*f-h₀-t*h₁+s*e+s^2*w by linear_combination hr]
      exact v.map_add_lt (v.map_add_lt (v.map_sub_lt
        (v.map_sub_lt hlead (hconst.trans hbad)) (hlin.trans hbad)) hh) (hsec.trans_lt hbad)
    rw [map_mul,map_mul,h2,one_mul] at hu
    exact (lt_irrefl _) hu
  have hst : v s < v t := by
    apply (mul_lt_mul_iff_right₀ (ht0.trans hc)).mp
    apply hS.trans_lt
    apply (mul_le_of_le_one_right zero_le ha).trans_lt
    rw [pow_two]
    exact mul_lt_mul_of_pos_right hc ht0
  have hsec' : v (s^2*w) < (v t)^2*v A := by
    rw [map_mul,map_pow]
    exact (mul_le_mul_of_nonneg_left hw zero_le).trans_lt
      (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hst zero_le (by decide : 2≠0)) ha0)
  have hse : v (s*e) < (v t)^2*v A := by
    rw [map_mul]
    apply (mul_le_of_le_one_right zero_le he).trans_lt
    rcases eq_or_lt_of_le (show 0 ≤ v s from zero_le) with h|h
    · rw [←h]
      exact hpos
    exact (lt_mul_of_one_lt_left h hc1).trans_le hS
  have hr' : v (2*c*s-t^2*f)<(v t)^2*v A := by
    rw [show 2*c*s-t^2*f=s*e+s^2*w-(h₀+t*h₁) by linear_combination hr]
    exact v.map_sub_lt (v.map_add_lt hse hsec') (v.map_add_lt hconst hlin)
  have htn := (_root_.map_ne_zero v).mp ht0.ne'
  constructor
  · rw [show c/t^2*s=c*s/t^2 by ring,map_div₀,map_mul,map_pow]
    exact (div_le_iff₀ (pow_pos ht0 2)).mpr (hS.trans_eq (mul_comm _ _))
  rw [show 2*(c/t^2)*s-f=(2*c*s-t^2*f)/t^2 by field_simp,map_div₀,map_pow]
  exact (div_lt_iff₀ (pow_pos ht0 2)).mpr (hr'.trans_eq (mul_comm _ _))

#print axioms fifth_tight
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB OrderedB AffineB
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000


variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

theorem linear_constant_control (t c x y h e D : F)
    (h2 : v 2=1) (hD : D≠0)
    (ht : 1<v t) (hy : v y ≤ v D)
    (hh : v h < (v t)^2*v D) (he : v e < v c)
    (hr : 2*c*x-t^2*y=h+x*e) :
    v (c/t^2*x) ≤ v D ∧ v (2*(c/t^2)*x-y)<v D := by
  have hD0 := pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr hD)
  have ht0 := zero_lt_one.trans ht
  have hc : v (2*c-e)=v c := by
    have h : v (2*c)=v c := by rw [map_mul,h2,one_mul]
    exact (v.map_sub_eq_of_lt_left (he.trans_eq h.symm)).trans h
  have hxc : v c*v x≤(v t)^2*v D := by
    rw [←hc,←map_mul,show (2*c-e)*x=t^2*y+h by linear_combination hr]
    apply v.map_add_le _ hh.le
    rw [map_mul,map_pow]
    exact mul_le_mul_of_nonneg_left hy zero_le
  have hxe : v (x*e)<(v t)^2*v D := by
    rw [mul_comm,map_mul]
    rcases eq_or_lt_of_le (show 0≤v x from zero_le) with h|h
    · rw [←h,mul_zero]
      exact mul_pos (pow_pos ht0 2) hD0
    exact (mul_lt_mul_of_pos_right he h).trans_le hxc
  have ht' := (_root_.map_ne_zero v).mp ht0.ne'
  constructor
  · rw [show c/t^2*x=c*x/t^2 by ring,map_div₀,map_mul,map_pow]
    exact (div_le_iff₀ (pow_pos ht0 2)).mpr (hxc.trans_eq (mul_comm _ _))
  rw [show 2*(c/t^2)*x-y=(2*c*x-t^2*y)/t^2 by field_simp,
    hr,map_div₀,map_pow]
  exact (div_lt_iff₀ (pow_pos ht0 2)).mpr ((v.map_add_lt hh hxe).trans_eq (mul_comm _ _))

theorem sixth_tight (t c s r g h₀ h₁ h₂ h₃ P E H B : F)
    (h2 : v 2=1) (hB : B≠0) (ht : 1<v t) (hc : v t<v c)
    (hd : v c < (v t)^2) (hs : v s < v t) (hg : v g≤v B)
    (h0 : v h₀ ≤ v B) (h1 : v h₁ ≤ v B) (h2' : v h₂ ≤ v B) (h3 : v h₃ ≤ v B)
    (hp : v P ≤ 1) (he : v E ≤ 1) (hH : v H ≤ v B)
    (hr : 2*c*r-t^2*g=c*H-h₀-t*h₁+s*h₂+s^2*h₃+r*(P-2*E*s)) :
    v (c/t^2*r) ≤ v B ∧ v (2*(c/t^2)*r-g)<v B := by
  have hb0 := pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr hB)
  have htt := hc.trans hd
  refine linear_constant_control v t c r g (c*H-h₀-t*h₁+s*h₂+s^2*h₃)
    (P-2*E*s) B h2 hB ht hg ?_ ?_ hr
  · refine v.map_add_lt (v.map_add_lt (v.map_sub_lt (v.map_sub_lt ?_ ?_) ?_) ?_) ?_
    · rw [map_mul]
      exact (mul_le_mul_of_nonneg_left hH zero_le).trans_lt
        (mul_lt_mul_of_pos_right hd hb0)
    · exact h0.trans_lt (lt_mul_of_one_lt_left hb0 (ht.trans htt))
    · rw [map_mul]
      exact (mul_le_mul_of_nonneg_left h1 zero_le).trans_lt
        (mul_lt_mul_of_pos_right htt hb0)
    · rw [map_mul]
      exact (mul_le_mul_of_nonneg_left h2' zero_le).trans_lt
        (mul_lt_mul_of_pos_right (hs.trans htt) hb0)
    rw [map_mul,map_pow]
    exact (mul_le_mul_of_nonneg_left h3 zero_le).trans_lt
      (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hs zero_le (by decide : 2≠0)) hb0)
  apply v.map_sub_lt (hp.trans_lt (ht.trans hc))
  rw [map_mul,map_mul,h2,one_mul]
  exact (mul_le_of_le_one_left zero_le he).trans_lt (hs.trans hc)

#print axioms linear_constant_control
#print axioms sixth_tight
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB OrderedB AffineB
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000


variable {F Γ R : Type} [Field F] [LinearOrderedCommGroupWithZero Γ]
  [CommRing R] [IsLocalRing R] [CharZero (IsLocalRing.ResidueField R)]
  (v : Valuation F Γ) (i : R →+* F) (hi : Function.Injective i)
  (hv : ∀ x, (∃ a, i a=x) ↔ v x≤1)
local notation "ρ" => IsLocalRing.residue R

include hi hv in
theorem mixed_low_four (t c μ A B s r f g h₀ e h l : F)
    (h3 : v 3=1) (ht : 1<v t) (hc : v t<v c) (hs : v s<v t)
    (hm : μ≠0) (ha : A≠0) (hb : B≠0)
    (h₁ : v (μ^2*(3*h₀-2*f*g))<v A*v B)
    (h₂ : (v μ)^2*v h≤v A*v B) (h₃ : (v μ)^2*v l≤v A*v B)
    (hrow : 0=h-t*h₀+s*l-c*e+2*s*r)
    (P S X Y U W η : R)
    (hP : i P=(t/c)/μ) (hS : i S=(c/t^2)/μ)
    (hX : i X=μ*f/A) (hY : i Y=μ*g/B)
    (hU : i U=μ*(c/t^2)*s/A) (hW : i W=μ*(c/t^2)*r/B)
    (he : i η=μ*(3*e)/A/B) :
    -ρ η*ρ S/3-2*ρ P*ρ S*ρ X*ρ Y/3+2*(ρ P)^2*ρ U*ρ W=0 := by
  have ht0 := zero_lt_one.trans ht
  have ht' := (_root_.map_ne_zero v).mp ht0.ne'
  have hc' := (_root_.map_ne_zero v).mp (ht0.trans hc).ne'
  have hm0 := pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr hm)
  have hp := (hv _).mp ⟨P,rfl⟩
  have hq := (hv _).mp ⟨S,rfl⟩
  rw [hP,map_div₀,div_le_one₀ hm0] at hp
  rw [hS,map_div₀,div_le_one₀ hm0] at hq
  have hτ : v (t⁻¹)≤(v μ)^2 := by
    rw [show t⁻¹=t/c*(c/t^2) by field_simp,map_mul,pow_two (v μ)]
    exact mul_le_mul hp hq zero_le zero_le
  have hj : v ((3*h₀-2*f*g)/t)<v A*v B := by
    rw [map_mul,map_pow] at h₁
    rw [div_eq_mul_inv,map_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_right hτ zero_le).trans_lt h₁
  have hcoeff (a b : F) (hsmall : v a<v t) (hlarge : (v μ)^2*v b≤v A*v B) :
      v (3*a*b/t^2)<v A*v B := by
    have h₀' : 0<v A*v B :=
      mul_pos (pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr ha))
        (pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr hb))
    rw [show 3*a*b/t^2=3*((a/t)*(t⁻¹*b)) by field_simp,map_mul,h3,one_mul,map_mul]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (show v (t⁻¹*b)≤v A*v B by
        rw [map_mul]
        exact (mul_le_mul_of_nonneg_right hτ zero_le).trans hlarge) zero_le)
    exact mul_lt_of_lt_one_left h₀' (by rw [map_div₀];exact (div_lt_one₀ ht0).mpr hsmall)
  have hconst := hcoeff 1 h (by rw [map_one];exact ht) h₂
  have hlin := hcoeff s l hs h₃
  let Z := -η*S-2*P*S*X*Y+6*P^2*U*W
  have heq : i Z=((3*h₀-2*f*g)/t-3*1*h/t^2-3*s*l/t^2)/(A*B) := by
    unfold Z
    simp only [map_add,map_sub,map_neg,map_mul,map_ofNat,map_pow,hP,hS,hX,hY,hU,hW,he]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ha hb) (pow_ne_zero 2 ht'))
    linear_combination (norm := (field_simp;ring)) -3*hrow
  have hz : ρ Z=0 := by
    apply strict_zero v i hi hv
    rw [heq,map_div₀,div_lt_one₀ (pos_iff_ne_zero.mpr
      ((_root_.map_ne_zero v).mpr (mul_ne_zero ha hb))),map_mul v A B]
    exact v.map_sub_lt (v.map_sub_lt hj hconst) hlin
  unfold Z at hz
  simp only [map_add,map_sub,map_neg,map_mul,map_ofNat,map_pow] at hz
  linear_combination hz/3

#print axioms mixed_low_four
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB OrderedB AffineB
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000


variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

/-- The two pure equations have the same strict bound after dividing by t³.
Here h₃ and h₄ are the constant displacement readouts, with h₄ already
computed at σs and σr. -/
theorem low_pair_limit (t c a s f μ A D h₀ h₁ h₂ h₃ h₄ : F)
    (h2 : v 2=1) (ht : 1 < v t) (hc : v t < v c) (hhi : v c < (v t)^2)
    (hm : v μ=v (t/c) ∨ v μ=v (c/t^2)) (hb : v μ*v D ≤ v A)
    (hd : D≠0)
    (h0 : v h₀≤v D) (h1 : v h₁≤v D) (h2' : v h₂≤v D)
    (h3 : v h₃≤v D) (h4 : v h₄≤v D)
    (hr : 0=h₀+t*h₁+t^2*h₂-t^3*(8*a+3*(s/t))-c*h₃-2*c*t*f+2*t^2*h₄) :
    v (-8*a-3*(s/t)-2*(c/t^2)*f) < v A := by
  let h := t⁻¹
  have ht0 := zero_lt_one.trans ht
  have hc0 := ht0.trans hc
  have htn := (_root_.map_ne_zero v).mp ht0.ne'
  have hcn := (_root_.map_ne_zero v).mp hc0.ne'
  have hh : v h < 1 := by unfold h;rw [map_inv₀];exact inv_lt_one_of_one_lt₀ ht
  have hσ : v (c/t^2)<1 := by rw [map_div₀,map_pow];exact (div_lt_one₀ (pow_pos ht0 2)).mpr hhi
  have hπ : v (t/c)<1 := by rw [map_div₀];exact (div_lt_one₀ hc0).mpr hc
  have hp : v h < v μ := by
    rw [show h=t/c*(c/t^2) by unfold h;field_simp,map_mul]
    have hσ0 := pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr (div_ne_zero hcn (pow_ne_zero 2 htn)))
    have hπ0 := pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr (div_ne_zero htn hcn))
    rcases hm with H|H
    · rw [H]
      exact mul_lt_of_lt_one_right hπ0 hσ
    rw [H]
    exact mul_lt_of_lt_one_left hσ0 hπ
  have hterm (x : F) (hx : v x ≤ v D) : v (h*x)<v A := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left hx zero_le).trans_lt
      ((mul_lt_mul_of_pos_right hp (pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr hd))).trans_le hb)
  have htop : -8*a-3*(s/t)-2*(c/t^2)*f =
      h*((c/t^2)*h₃)-h*(h*(h*h₀))-h*(h*h₁)-h*h₂-h*(2*h₄) := by
    apply mul_left_cancel₀ (pow_ne_zero 3 htn)
    unfold h
    linear_combination (norm := (field_simp;ring)) -hr
  rw [htop]
  refine v.map_sub_lt (v.map_sub_lt (v.map_sub_lt
    (v.map_sub_lt (hterm _ ?_) (hterm _ ?_)) (hterm _ ?_)) (hterm _ h2')) (hterm _ ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_left zero_le hσ.le).trans h3
  · rw [map_mul,map_mul]
    exact (mul_le_of_le_one_left zero_le hh.le).trans ((mul_le_of_le_one_left zero_le hh.le).trans h0)
  · rw [map_mul]
    exact (mul_le_of_le_one_left zero_le hh.le).trans h1
  rw [map_mul,h2,one_mul]
  exact h4

variable {R : Type} [CommRing R] [IsLocalRing R]
  (i : R →+* F) (hinj : Function.Injective i)
  (hv : ∀ x, (∃ a, i a=x) ↔ v x ≤ 1)
local notation "ρ" => IsLocalRing.residue R

include hinj hv in
theorem pair_to_residue (t c μ A a f s : F) (P S α F₀ S₀ : R)
    (ht : t≠0) (hc : c≠0) (hm : μ≠0) (ha : A≠0)
    (hP : i P=(t/c)/μ) (hS : i S=(c/t^2)/μ)
    (hα : i α=a/A) (hf : i F₀=μ*f/A) (hs : i S₀=μ*(c/t^2)*s/A)
    (hr : v (-8*a-3*(s/t)-2*(c/t^2)*f) < v A) :
    -8*ρ α-3*ρ P*ρ S₀-2*ρ S*ρ F₀=0 := by
  have eq : i (-8*α-3*P*S₀-2*S*F₀)=(-8*a-3*(s/t)-2*(c/t^2)*f)/A := by
    simp only [map_sub,map_mul,map_neg,map_ofNat,hP,hS,hα,hf,hs]
    field_simp
  have hz := strict_zero v i hinj hv (-8*α-3*P*S₀-2*S*F₀) (by
    rw [eq,map_div₀]
    exact (div_lt_one₀ (pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr ha))).mpr hr)
  simpa only [map_sub,map_mul,map_neg,map_ofNat] using hz

#print axioms low_pair_limit
#print axioms pair_to_residue
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
