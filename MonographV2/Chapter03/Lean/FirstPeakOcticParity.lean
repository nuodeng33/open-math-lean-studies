import FirstPeakWeights
import FirstPolePSigned

/-! The centered odd triple at an octic place cannot have size equal to the cube of the physical scale. Descent uses the original octic coefficient, so no extension of the sign action is needed. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open MF25.ReflectionSixthPacket.Chart
namespace Octic

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

def left (v : Valuation K Γ) (Y : K[X]) (w : RowInput K) :=
  max (v (w.a-3*Y.coeff 30/8)) (max (v w.f) (v w.s))
def right (v : Valuation K Γ) (Y : K[X]) (w : RowInput K) :=
  max (v (w.b-3*Y.coeff 29/8)) (max (v w.g) (v w.r))

variable [CharZero K] [Algebra PencilField K] {v : Valuation K Γ}
    {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}

def shifted (w : RowInput K) (z : K) : RowInput K := {w with s:=z*w.s,r:=z*w.r}

theorem separate_shift (hs : supports v q σ) (hq : retainedAway q)
    (h : Passage v (original K σ) ρ) (hd : (inputAt (original K σ) ρ).d=1)
    {z : K} (hz : z=1 ∨ z=(inputAt (original K σ) ρ).t⁻¹) :
    right v (targetAt (original K σ) ρ) (shifted (inputAt (original K σ) ρ) z)≠v ρ^3 := by
  let w := inputAt (original K σ) ρ
  let Y := targetAt (original K σ) ρ
  let φ := firstMap σ
  obtain ⟨_,b,d,_,g,_,st,_,_,r,_⟩ := source_signed
  have e : ρ^4*φ sourceRows.d=1 := (source_grade σ ρ 2).symm.trans hd
  have t : (φ sourceRows.d)⁻¹=ρ^4 := inv_eq_of_mul_eq_one_left e
  have hb : w.b=ρ^3*φ sourceRows.b := source_grade σ ρ 1
  have hy : Y.coeff 29=ρ^3*φ sourceLabel := by
    have y : Y.coeff 29=ρ^3*target K dst₁ 29 := h.coefficient 29
    rw [y,←label_image σ]
    rfl
  have hg : w.g=ρ^7*φ sourceRows.G := source_grade σ ρ 4
  have hr : w.r=ρ^11*φ sourceRows.r := source_grade σ ρ 10
  have avoid (z : PencilSource) (s : fractionSign P31 z= -z)
      {x : K} (e : x=ρ^3*φ z) : v x≠v ρ^3 := by
    rw [e,map_mul,map_pow]
    intro k
    have a := mul_left_cancel₀ (pow_ne_zero 3 (v.ne_zero_iff.mpr h.nz))
      (k.trans (mul_one _).symm)
    exact (small_source hs hq s (show firstMap σ z=φ z from rfl) a.le).ne a
  have eb : v (w.b-3*Y.coeff 29/8)≠v ρ^3 := by
    apply avoid (sourceRows.b-3*sourceLabel/8) (by
      rw [map_sub,map_div₀,map_mul,b,source_label_sign,map_ofNat,map_ofNat]
      ring)
    rw [hb,hy,map_sub,map_div₀,map_mul,map_ofNat,map_ofNat]
    ring
  have eg : v w.g≠v ρ^3 := by
    apply avoid (sourceRows.d⁻¹*sourceRows.G) (by rw [map_mul,map_inv₀,d,g,mul_neg])
    rw [hg,map_mul,map_inv₀,t]
    ring
  have er : v (z*w.r)≠v ρ^3 := by
    rcases hz with z1|z2
    · rw [z1,one_mul]
      apply avoid ((sourceRows.d⁻¹)^2*sourceRows.r) (by rw [map_mul,map_pow,map_inv₀,d,r,mul_neg])
      rw [hr,map_mul,map_pow,map_inv₀,t]
      ring
    have ht : w.t=ρ^8*φ sourceRows.t := source_grade σ ρ 6
    change z=w.t⁻¹ at z2
    apply avoid (sourceRows.t⁻¹*sourceRows.r) (by rw [map_mul,map_inv₀,st,r,mul_neg])
    rw [z2,ht,hr,map_mul,map_inv₀,mul_inv]
    field_simp [h.nz]
  have both {a b c : Γ} (u : a≠c) (v : b≠c) : max a b≠c := by
    rcases le_total a b with p|p
    · rwa [max_eq_right p]
    rwa [max_eq_left p]
  exact both eb (both eg er)

theorem separate (hs : supports v q σ) (hq : retainedAway q)
    (h : Passage v (original K σ) ρ) (hd : (inputAt (original K σ) ρ).d=1) :
    right v (targetAt (original K σ) ρ) (inputAt (original K σ) ρ)≠v ρ^3 := by
  simpa only [shifted,one_mul] using separate_shift hs hq h hd (z:=1) (Or.inl rfl)

theorem separate_square (hs : supports v q σ) (hq : retainedAway q)
    (h : Passage v (original K σ) ρ) (hd : (inputAt (original K σ) ρ).d=1) :
    right v (targetAt (original K σ) ρ) (inputAt (original K σ) ρ)^2≠v ρ^6 := by
  intro e
  apply separate hs hq h hd
  apply (pow_left_inj₀ zero_le zero_le (by decide : (2:ℕ)≠0)).mp
  rw [e,←pow_mul]

#print axioms separate_shift
#print axioms separate
#print axioms separate_square
end Octic
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
