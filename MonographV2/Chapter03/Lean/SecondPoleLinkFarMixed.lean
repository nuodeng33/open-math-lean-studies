import SecondPoleLinkFarRead

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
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


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource


theorem second_far_ten (q : SecondActualPrime) (A B : PencilSource) (hF : SecondFarFrame q A B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : (secondV q secondOriginalEvenRow.t)^2≤secondV q secondOriginalEvenRow.c) :
    let v := secondV q
    let z := secondOriginalEvenRow
    v ((z.t^2/z.c)*(trueParam*secondN+120*actualSecondShiftedA*secondFiniteShiftedB)-
      6*secondFiniteActualH1.snd)<v A*v B := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  have h2 : v (2:PencilSource)=1 := secondAdic_nat_unit q 2 (by decide)
  have h3 : v (3:PencilSource)=1 := secondAdic_nat_unit q 3 (by decide)
  have h8 : v (8:PencilSource)=1 := secondAdic_nat_unit q 8 (by decide)
  let M := v A*v B
  have hm : 0<M := mul_pos hF.pos (zero_lt_one.trans_le hF.big)
  obtain ⟨O,L,Q,D,Z,e,E,ho,hl,hq,hc₀,hd',hE,hξ,hz,hr10⟩ :=
    second_far_readout q A B hF hd ht
  let Y := secondOriginalDualTarget
  let T := sectionT Y secondOriginalDualRow
  let C := (tenCut (vOf Y T) (wOf Y T) (pOf Y T)).snd
  let W' := actualSecondShiftedA*u.g+secondFiniteShiftedB*z.f
  have hσ : 1≤v (z.c/z.t^2) := by
    rw [map_div₀,map_pow]
    exact (one_le_div₀ (pow_pos (zero_lt_one.trans ht) 2)).mpr hc
  have lt (x : PencilSource) (h : v (z.t*x)≤M) : v x<M := by
    rw [map_mul] at h
    exact (mul_lt_mul_iff_right₀ (zero_lt_one.trans ht)).mp
      (h.trans_lt (lt_mul_of_one_lt_left hm ht))
  have hD := lt D hd'
  have hC := lt E (by
    rw [map_mul] at hE
    exact (le_mul_of_one_le_left zero_le hσ).trans hE)
  have he : v e<M := by
    have h : v (z.x*secondFiniteActualH.snd)<M := hF.eta
    rwa [hξ,map_mul,h3,one_mul] at h
  have hp : v (16*e+2*E)<M := by
    apply v.map_add_lt
    · rw [map_mul];exact (mul_le_of_le_one_left zero_le (smallNumber v 16)).trans_lt he
    rw [map_mul,h2,one_mul];exact hC
  have hneg : v (-C)≤M := by rw [v.map_neg];exact hc₀
  have hh := far_ten v z.t z.c Z D (-16*secondFiniteActualH1.snd-48*W') (16*e+2*E)
    (-C) O L Q M ht hc hm ho hl hq hD hp hneg hr10
  let δ := z.t^2/z.c
  have ha : v (actualSecondShiftedA*(8*δ*secondFiniteShiftedB+2*u.g))<M := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right hF.alpha zero_le).trans_lt
      (mul_lt_mul_of_pos_left hF.ninth hF.pos)
  have hb : v (secondFiniteShiftedB*(8*δ*actualSecondShiftedA+2*z.f))<M := by
    rw [map_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left hF.beta zero_le).trans_lt
      (mul_lt_mul_of_pos_right hF.eighth (zero_lt_one.trans_le hF.big))
  let R' := δ*Z+(-16*secondFiniteActualH1.snd-48*W')
  have hhh : v (3*R')<M := by rw [map_mul,h3,one_mul];exact hh
  have hab := v.map_add_lt ha hb
  have heq : 8*(δ*(trueParam*secondN+120*actualSecondShiftedA*secondFiniteShiftedB)-
       6*secondFiniteActualH1.snd)=
     3*R'+72*(actualSecondShiftedA*(8*δ*secondFiniteShiftedB+2*u.g)+
       secondFiniteShiftedB*(8*δ*actualSecondShiftedA+2*z.f)) := by
    unfold R' W'
    linear_combination -δ*hz
  have hhh' := v.map_add_lt hhh
    ((show v (72*(actualSecondShiftedA*(8*δ*secondFiniteShiftedB+2*u.g)+
       secondFiniteShiftedB*(8*δ*actualSecondShiftedA+2*z.f)))<M by
      rw [map_mul];exact (mul_le_of_le_one_left zero_le (smallNumber v 72)).trans_lt hab))
  rw [←heq,map_mul,h8,one_mul] at hhh'
  exact hhh'

#print axioms second_far_ten

end
end MultiplicationBudget.BReflection.Semilinear



