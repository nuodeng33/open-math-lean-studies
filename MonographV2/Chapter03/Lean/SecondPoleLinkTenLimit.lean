import SecondPoleLinkMiddleRange

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB OrderedB AffineB
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

variable {F Γ R : Type} [Field F] [LinearOrderedCommGroupWithZero Γ]
  [CommRing R] [IsLocalRing R] [CharZero (IsLocalRing.ResidueField R)]
  (v : Valuation F Γ) (i : R →+* F) (hi : Function.Injective i)
  (hv : ∀ x, (∃ a, i a=x) ↔ v x≤1)
local notation "ρ" => IsLocalRing.residue R

def tenLeading (π σ a b f g s r n e j c₁ c₂ : F) :=
  -192*a*b+8*n-216*π*(a*r+b*s)-96*π^2*s*r+
    σ*(48*e-144*(a*g+b*f)-48*j)-32*π*σ*(f*r+g*s)+16*π*σ*(c₁*r+c₂*s)

include hi hv in
theorem mixed_low_ten (π σ μ A B a b f g s r n e j c₁ c₂ : F)
    (hμ : μ≠0) (ha : A≠0) (hb : B≠0)
    (hrow : v (tenLeading π σ a b f g s r n e j c₁ c₂)<v A*v B)
    (P S α β F₀ G₀ S₀ R₀ Q₁ Q₂ N η J : R)
    (hP : i P=π/μ) (hS : i S=σ/μ)
    (hα : i α=a/A) (hβ : i β=b/B) (hF : i F₀=μ*f/A) (hG : i G₀=μ*g/B)
    (hU : i S₀=μ*s/A) (hW : i R₀=μ*r/B)
    (h₁ : i Q₁=μ*c₁/A) (h₂ : i Q₂=μ*c₂/B)
    (hn : i N=n/A/B) (hη : i η=μ*(3*e)/A/B) (hJ : i J=μ*j/(A*B)) :
    -8*ρ α*ρ β+ρ N/3-9*ρ P*(ρ α*ρ R₀+ρ β*ρ S₀)-4*(ρ P)^2*ρ S₀*ρ R₀+
      ρ S*(2*ρ η/3-6*(ρ α*ρ G₀+ρ β*ρ F₀)-2*ρ J)-
      4*ρ P*ρ S*(ρ F₀*ρ R₀+ρ G₀*ρ S₀)/3+2*ρ P*ρ S*(ρ Q₁*ρ R₀+ρ Q₂*ρ S₀)/3=0 := by
  let Z := -192*α*β+8*N-216*P*(α*R₀+β*S₀)-96*P^2*S₀*R₀+
    S*(16*η-144*(α*G₀+β*F₀)-48*J)-32*P*S*(F₀*R₀+G₀*S₀)+16*P*S*(Q₁*R₀+Q₂*S₀)
  have hz : i Z=tenLeading π σ a b f g s r n e j c₁ c₂/(A*B) := by
    unfold Z tenLeading
    simp only [map_add,map_mul,map_neg,map_sub,map_pow,map_ofNat,hP,hS,hα,hβ,hF,hG,hU,hW,
      h₁,h₂,hn,hη,hJ]
    field_simp
    ring
  have hab := mul_pos (pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr ha))
    (pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr hb))
  have h : ρ Z=0 := by
    apply strict_zero v i hi hv
    rw [hz,map_div₀,map_mul v A B]
    exact (div_lt_one₀ hab).mpr hrow
  unfold Z at h
  simp only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat] at h
  linear_combination h/24

#print axioms tenLeading
#print axioms mixed_low_ten

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

