import SecondPoleLinkFarMixed

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist.Terminal SecondPole

theorem second_far_rows (q : SecondActualPrime) (A B : PencilSource) (hF : SecondFarFrame q A B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : (secondV q secondOriginalEvenRow.t)^2≤secondV q secondOriginalEvenRow.c) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let δ := z.t^2/z.c
    let a := actualSecondShiftedA
    let b := secondFiniteShiftedB
    v (δ*secondFiniteActualH.snd-6*secondFiniteActualH1.snd)<v A*v B ∧
      v (δ*(secondFiniteActualH1.snd-64*δ*a*b)+secondFiniteActualH0.snd)<v A*v B := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let δ := z.t^2/z.c
  let σ := z.c/z.t^2
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  let M := v A*v B
  let J := secondFiniteActualH1.snd
  let H₀ := secondFiniteActualH0.snd
  have htp := zero_lt_one.trans ht
  have htc : v z.t<v z.c := (show v z.t<v z.t^2 by
    rw [pow_two];exact lt_mul_of_one_lt_left htp ht).trans_le hc
  have hδ : v δ≤1 := by
    rw [show δ=z.t^2/z.c from rfl,map_div₀,map_pow]
    exact (div_le_one₀ (zero_lt_one.trans (ht.trans htc))).mpr hc
  have hp := zero_lt_one.trans_le hF.big
  have hm := mul_pos hF.pos hp
  have ha0 := (_root_.map_ne_zero v).mp hF.pos.ne'
  have hb0 := (_root_.map_ne_zero v).mp hp.ne'
  have h3 : v (3:PencilSource)=1 := secondAdic_nat_unit q 3 (by decide)
  have h4 : v (4:PencilSource)=1 := secondAdic_nat_unit q 4 (by decide)
  constructor
  · rw [second_normal_top,add_comm]
    exact second_far_ten q A B hF hd ht hc
  obtain ⟨O,L,Q,E,e,ho,hl,hq,he,hξ,hrow⟩ := second_seventh_coefficients q A B ha0 hb0
    hF.small.le hF.param hF.big hF.a hF.b hd hF.f hF.g ht htc hF.scaledS hF.scaledR
  have hη : v e<M := by
    have h : v (z.x*secondFiniteActualH.snd)<M := hF.eta
    rwa [hξ,map_mul,h3,one_mul] at h
  have hs : v (2*(σ*z.s)-z.f)<v A := by rw [←mul_assoc];exact hF.fifth
  have hr : v (2*(σ*u.r)-u.g)<v B := by rw [←mul_assoc];exact hF.sixth
  have h : v (δ*(J+8*(a*u.g+b*z.f))+H₀)<M :=
    far_seven v z.t z.c z.f u.g a b (σ*u.r) (σ*z.s) e J H₀ O L Q E _ _
      ht hc hm hF.f hF.g hF.alpha hF.beta hF.scaledS hF.scaledR hs hr hη ho hl hq he h4 hrow
  have ha : v (a*(8*δ*b+2*u.g))<M := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right hF.alpha zero_le).trans_lt (mul_lt_mul_of_pos_left hF.ninth hF.pos)
  have hb : v (b*(8*δ*a+2*z.f))<M := by
    rw [map_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left hF.beta zero_le).trans_lt (mul_lt_mul_of_pos_right hF.eighth hp)
  have hh : v (4*δ*(a*(8*δ*b+2*u.g)+b*(8*δ*a+2*z.f)))<M := by
    rw [map_mul,map_mul,h4,one_mul]
    exact (mul_le_of_le_one_left zero_le hδ).trans_lt (v.map_add_lt ha hb)
  have h' := v.map_sub_lt h hh
  rw [show δ*(J+8*(a*u.g+b*z.f))+H₀-4*δ*(a*(8*δ*b+2*u.g)+b*(8*δ*a+2*z.f))=
    δ*(J-64*δ*a*b)+H₀ by ring] at h'
  exact h'

#print axioms second_far_rows

end
end MultiplicationBudget.BReflection.Semilinear

