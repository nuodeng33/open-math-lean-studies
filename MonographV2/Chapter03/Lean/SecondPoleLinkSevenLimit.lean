import SecondPoleLinkMiddleRange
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
/-- Read the mixed seventh equation after multiplying the physical row
by four and clearing the two tagged pure equations. The correction to
h₀ is retained until the final residue map. -/
theorem mixed_low_seven (π σ μ A B a b f g s r e h j X d : F)
    (h3 : v 3=1) (h4 : v 4=1)
    (_hμ : μ≠0) (hm : v μ<1) (hs : v σ≤v μ)
    (ha : A≠0) (hb : B≠0)
    (he : v μ*v e ≤ v A*v B)
    (h₀ : v (μ^2*(3*h-2*f*g))<v A*v B)
    (hx : v X ≤ 1) (hd : v d ≤ v A*v B)
    (hrow : 0=6*e-4*j-24*(a*g+b*f)-16*(a*r+b*s)-8*π*(f*r+g*s)-4*σ*h+σ*e*X+d)
    (P S α β F₀ G₀ S₀ R₀ η J : R)
    (hP : i P=π/μ) (hS : i S=σ/μ)
    (hα : i α=a/A) (hβ : i β=b/B) (hF : i F₀=μ*f/A) (hG : i G₀=μ*g/B)
    (hU : i S₀=μ*s/A) (hW : i R₀=μ*r/B)
    (hη : i η=μ*(3*e)/A/B) (hJ : i J=μ*j/(A*B)) :
    ρ η/2-6*(ρ α*ρ G₀+ρ β*ρ F₀)-4*(ρ α*ρ R₀+ρ β*ρ S₀)-
      2*ρ P*(ρ F₀*ρ R₀+ρ G₀*ρ S₀)-2*ρ S*ρ F₀*ρ G₀/3-ρ J=0 := by
  let Z := 6*η-72*(α*G₀+β*F₀)-48*(α*R₀+β*S₀)-
    24*P*(F₀*R₀+G₀*S₀)-8*S*F₀*G₀-12*J
  have heq : i Z=(4*(μ*σ*(3*h-2*f*g))-3*(σ*(μ*e)*X)-3*(μ*d))/(A*B) := by
    unfold Z
    simp only [map_sub,map_add,map_mul,map_ofNat,hP,hS,hα,hβ,hF,hG,hU,hW,hη,hJ]
    apply mul_left_cancel₀ (mul_ne_zero ha hb)
    linear_combination (norm := (field_simp;ring)) -3*μ*hrow
  have hab := mul_pos (pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr ha))
    (pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr hb))
  have h₁ : v (4*(μ*σ*(3*h-2*f*g))) < v A*v B := by
    rw [map_mul,h4,one_mul,map_mul,map_mul]
    rw [map_mul,map_pow,pow_two] at h₀
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs zero_le) zero_le).trans_lt h₀
  have h₂ : v (3*(σ*(μ*e)*X)) < v A*v B := by
    rw [map_mul,h3,one_mul,map_mul,map_mul,map_mul]
    exact (mul_le_of_le_one_right zero_le hx).trans_lt
      ((mul_le_mul_of_nonneg_left he zero_le).trans_lt (mul_lt_of_lt_one_left hab (hs.trans_lt hm)))
  have h₃ : v (3*(μ*d)) < v A*v B := by
    rw [map_mul,h3,one_mul,map_mul]
    exact (mul_le_mul_of_nonneg_left hd zero_le).trans_lt (mul_lt_of_lt_one_left hab hm)
  have hz : ρ Z=0 := by
    apply strict_zero v i hi hv
    rw [heq,map_div₀,map_mul v A B]
    exact (div_lt_one₀ hab).mpr (v.map_sub_lt (v.map_sub_lt h₁ h₂) h₃)
  unfold Z at hz
  simp only [map_add,map_sub,map_mul,map_ofNat] at hz
  linear_combination hz/12

#print axioms mixed_low_seven
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
