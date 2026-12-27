import FirstPoleScales
import FirstPoleWideRowThree

/-! Strict separation at a retained place follows by applying the involution to a single integral product in the original field. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]


open MF25.ReflectionSixthPacket.Chart

variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}

variable {q : FirstPlaces} {σ : FirstEmb K}

theorem odd_product (hq : retainedAway q) (hs : supports A.valuation q σ) :
    let x := original K σ
    let a := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y a
    let ω := (wOf Y T).coeff 1/3
    a.x≠0 → A.valuation (ω^2)≠A.valuation ((a.x⁻¹)^2) := by
  intro x a Y T ω ne e
  let c := (3*sourceRows.b-sourceLabel)/3*sourceRows.alpha
  have u : fractionSign P31 c= -c := by
    obtain ⟨_,b,_,_,_,d,_⟩ := source_signed
    unfold c
    rw [map_mul,map_div₀,map_sub,map_mul,map_ofNat,b,source_label_sign,d]
    ring
  have row : sendRaw (firstMap σ) sourceRows=originalRows x.val :=
    (rows_image σ).trans (actual_extract x).symm
  have b : σ sourceRows.b=a.b := congrArg Raw.b row
  have d : σ sourceRows.alpha=a.x := congrArg Raw.alpha row
  have y : σ sourceLabel=Y.coeff 29 := by
    rw [label_image]
    change target K dst₁ 29=values (AffineB.F x.val) 29
    rw [(AffineB.output_iff _ _).mp x.property]
  have w : (wOf Y T).coeff 1=3*a.b-Y.coeff 29 :=
    (actual_second_H_constant (show Centered Y 32 from AffineB.F_top _) a).2.2.2.1
  have j : σ c=ω*a.x := by
    unfold c ω
    rw [map_mul,map_div₀,map_sub,map_mul,map_ofNat,b,y,d,w]
  rw [map_pow,map_pow] at e
  have v := (pow_left_inj₀ zero_le zero_le (by decide : (2:ℕ)≠0)).mp e
  have k : A.valuation (σ c)=1 := by
    rw [j,map_mul,v,←map_mul,inv_mul_cancel₀ ne,map_one]
  exact (strict_odd_at hq hs c u k.le).ne k

#print axioms odd_product
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
