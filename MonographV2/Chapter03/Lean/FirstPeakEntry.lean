import FirstPeakModel

/-! The sixth center can be tested on the physical high-slot scale.
The actual fifth pivot need only be nonzero, and the sixth pivot
only a unit. No normalization of its phase is needed. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open MF25.ReflectionSixthPacket.Chart MF25.ReflectionSixthPacket.Dilation
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 30000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

def rescale (ρ : K) (x : Raw K) : Raw K :=
  ⟨ρ^2*x.a,ρ^3*x.b,ρ^4*x.d,ρ^6*x.F,ρ^7*x.G,ρ^4*x.alpha,ρ^8*x.t,
    ρ^8*x.u,ρ^12*x.c,ρ^10*x.s,ρ^11*x.r,ρ^9*x.P⟩

theorem cubic_invariant {ρ : K} (hr : ρ≠0) (z : K) (x : Raw K) :
    cubicRows (ρ^3*z) (rescale ρ x)=cubicRows z x := by
  ext <;> simp only [cubicRows,rescale,div_eq_mul_inv,mul_pow,inv_pow,mul_inv_rev]
  all_goals field_simp

variable (v : Valuation K Γ)

def Entrance (z : K) (x : Raw K) :=
  x.G≠0 ∧ v x.a<1 ∧ v x.b<v x.G ∧ v x.d<1 ∧ v x.s<1 ∧ v x.G<1 ∧
    1<v x.alpha ∧ v x.t<1 ∧ v x.P<v x.G ∧ v (x.c/x.F^2-2/27)<1 ∧
    v x.r<v x.G ∧ v z<v x.G

theorem entrance_center {z r : K} {x : Raw K} (hf : v x.F=1)
    (hr : v r<1) (h : Entrance v z x) : center v r (cubicRows z x) := by
  obtain ⟨hg,a,b,d,s,g,α,t,p,c,y,w⟩ := h
  have u : v x.F⁻¹=1 := by rw [map_inv₀,hf,inv_one]
  have cube {x : K} (e : v x<1) : v x^3<1 := pow_lt_one₀ zero_le e (by decide)
  have ratio {y : K} (e : v y<v x.G) : v y^3/v x.G^3<1 := by
    apply (div_lt_one₀ (pow_pos (pos_of_ne_zero (v.ne_zero_iff.mpr hg)) _)).mpr
    exact pow_lt_pow_left₀ e zero_le (by decide)
  refine ⟨hr,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change v (x.F⁻¹*x.a^3)<1
    rw [map_mul,u,one_mul,map_pow]
    exact cube a
  · change v (x.b^3/((x.F⁻¹)^2*x.G^3))<1
    rw [map_div₀,map_pow,map_mul,map_pow,u,one_pow,one_mul,map_pow]
    exact ratio b
  · change v ((x.F⁻¹)^2*x.d^3)<1
    rw [map_mul,map_pow,u,one_pow,one_mul,map_pow]
    exact cube d
  · change v ((x.F⁻¹)^5*x.s^3)<1
    rw [map_mul,map_pow,u,one_pow,one_mul,map_pow]
    exact cube s
  · change v ((x.F⁻¹)^7*(x.G^2)^3)<1
    rw [map_mul,map_pow,u,one_pow,one_mul,map_pow,map_pow]
    exact pow_lt_one₀ zero_le (pow_lt_one₀ zero_le g (by decide)) (by decide)
  · change v (((x.F⁻¹)^2*x.alpha^3)⁻¹)<1
    rw [map_inv₀,map_mul,map_pow,u,one_pow,one_mul,map_pow]
    exact (inv_lt_one₀ (pow_pos (zero_lt_one.trans α) _)).mpr (one_lt_pow₀ α (by decide))
  · change v ((x.F⁻¹)^4*x.t^3)<1
    rw [map_mul,map_pow,u,one_pow,one_mul,map_pow]
    exact cube t
  · change v (x.F⁻¹*x.P^3/x.G^3)<1
    rw [map_div₀,map_mul,u,one_mul,map_pow,map_pow]
    exact ratio p
  · change v ((x.F⁻¹)^2*x.c-2/27)<1
    rw [inv_pow,mul_comm,←div_eq_mul_inv]
    exact c
  · change v ((x.F⁻¹)^2*x.r^3/x.G^3)<1
    rw [map_div₀,map_mul,map_pow,u,one_pow,one_mul,map_pow,map_pow]
    exact ratio y
  · change v (z^3/((x.F⁻¹)^2*x.G^3))<1
    rw [map_div₀,map_pow,map_mul,map_pow,u,one_pow,one_mul,map_pow]
    exact ratio w

variable {v} [CharZero K] [Algebra PencilField K]
    {x : AffineB.Fiber (target K dst₁)} {ρ : K} (h : Passage v x ρ)
include h

theorem Passage.attachment :
    attach (targetAt x ρ) (inputAt x ρ)=rescale ρ (originalRows x.val) := by
  apply Raw.ext
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  change (pOf (targetAt x ρ) (sectionT (targetAt x ρ) (inputAt x ρ))).coeff 11=_
  rw [targetAt,inputAt,section_dilates h.nz (AffineB.F_top _),
    (big h.nz (section_center _ _)).2,exact_slot h.nz 20 11 (by decide)]
  rfl

theorem Passage.packet_of_entrance [IsAlgClosed K] (hf : v (inputAt x ρ).f=1)
    (he : Entrance v (ρ^3*target K dst₁ 29) (attach (targetAt x ρ) (inputAt x ρ))) :
    packet v x := by
  let y := originalRows x.val
  have f : v (ρ^6*y.F)=1 := hf
  have neF : y.F≠0 := by
    intro e
    rw [e,mul_zero,map_zero] at f
    exact zero_ne_one f
  have small : v y.F⁻¹<1 := by
    rw [map_mul] at f
    have a : v y.F⁻¹=v (ρ^6) := by rw [map_inv₀];exact (eq_inv_of_mul_eq_one_left f).symm
    rw [a,map_pow]
    exact pow_lt_one₀ zero_le h.small (by decide)
  rw [h.attachment] at he
  have neG : y.G≠0 := right_ne_zero_of_mul he.1
  have neA : y.alpha≠0 := by
    have e : 1<v (ρ^4*y.alpha) := he.2.2.2.2.2.2.1
    intro hα
    rw [hα,mul_zero,map_zero] at e
    exact (not_lt_of_ge zero_le) e
  rw [packet,←actual_extract,packet_test]
  have e := entrance_center v f small he
  rw [cubic_invariant h.nz] at e
  exact ⟨neF,neG,neA,e⟩

#print axioms cubic_invariant
#print axioms entrance_center
#print axioms Passage.attachment
#print axioms Passage.packet_of_entrance
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
