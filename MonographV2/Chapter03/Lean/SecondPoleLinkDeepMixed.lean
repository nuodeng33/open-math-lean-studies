import SecondPoleLinkDeepPairBounds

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


def deepEntry :=
  24*secondFiniteActualH1.snd+72*(actualSecondShiftedA*secondOriginalOddRow.g+
    secondFiniteShiftedB*secondOriginalEvenRow.f)-12*(secondOriginalEvenRow.x*secondFiniteActualH.snd)

def deepTop := 8*(trueParam*secondN)-192*actualSecondShiftedA*secondFiniteShiftedB

theorem second_deep_mixed_low (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondFarFrame q A B) (hd : secondV q secondOriginalEvenRow.d≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : (secondV q secondOriginalEvenRow.t)^2<secondV q secondOriginalEvenRow.c) :
    let z := secondOriginalEvenRow
    let v := secondV q
    let δ := z.t^2/z.c
    v (3*squareMixedIntercept.snd+2*z.t*deepEntry-z.t*δ*deepTop)≤v δ*(v A*v B) := by
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let v := secondV q
  let δ := z.t^2/z.c
  let σ := z.c/z.t^2
  let Y := secondOriginalDualTarget
  let T := sectionT Y secondOriginalDualRow
  let C := (tenCut (vOf Y T) (wOf Y T) (pOf Y T)).snd
  let R := squareMixedIntercept.snd
  let M := v A*v B
  let U := actualSecondShiftedA*u.g+secondFiniteShiftedB*z.f
  let H := z.x*secondFiniteActualH.snd
  let J := secondFiniteActualH1.snd
  have htp := zero_lt_one.trans ht
  have ht0 : z.t≠0 := (_root_.map_ne_zero v).mp htp.ne'
  have hc0 : z.c≠0 := (_root_.map_ne_zero v).mp ((pow_pos htp 2).trans hc).ne'
  have hσ : δ*σ=1 := by unfold δ σ;field_simp
  have h3 : v (3:PencilSource)=1 := secondAdic_nat_unit q 3 (by decide)
  obtain ⟨O,L,Q,D,Z,e,E,ho,hl,hq,_,hd',hE,hξ,hz,hr⟩ := second_far_readout q A B F hd ht
  have hC := (second_deep_cut_delta q A B F hd ht hc).2.2
  have he : v (z.t*e)≤v δ*M := by
    have h := second_deep_eta q A B F hd ht hc
    dsimp only at h
    rw [hξ,mul_left_comm,map_mul,h3,one_mul] at h
    exact h.le
  have hE' : v (z.t*E)≤v δ*M := by
    have h : v (δ*(σ*(z.t*E)))≤v δ*M := by
      rw [map_mul];exact mul_le_mul_of_nonneg_left hE zero_le
    rwa [←mul_assoc,hσ,one_mul] at h
  let X := -(3*(C-R))-24*(z.t*e)+6*(z.t*E)
  have hX : v X≤v δ*M := by
    apply v.map_add_le
    · apply v.map_sub_le
      · rw [v.map_neg,map_mul,h3,one_mul];exact hC
      rw [map_mul];exact (mul_le_of_le_one_left zero_le (smallNumber v 24)).trans he
    rw [map_mul];exact (mul_le_of_le_one_left zero_le (smallNumber v 6)).trans hE'
  have h₀ : v (3*O)≤M := by rw [map_mul,h3,one_mul];exact ho
  have h₁ : v (3*L)≤M := by rw [map_mul,h3,one_mul];exact hl
  have h₂ : v (3*(Q+z.t*D))≤M := by rw [map_mul,h3,one_mul];exact v.map_add_le hq hd'
  refine deep_low v z.t z.c (3*O) (3*L) (3*(Q+z.t*D)) (3*R) deepTop deepEntry X M
    ht hc h₀ h₁ h₂ hX ?_
  have hz' : deepTop=3*Z := hz.symm
  change H=3*e at hξ
  change 0=z.t^3*(Z+D)+z.c*z.t*((-16*J-48*U)+(16*e+2*E))+z.c*(-C)+O+z.t*L+z.t^2*Q at hr
  rw [hz',show deepEntry=24*J+72*U-12*H from rfl]
  unfold X
  linear_combination 3*hr-24*z.c*z.t*hξ

#print axioms deepEntry
#print axioms deepTop
#print axioms second_deep_mixed_low

end
end MultiplicationBudget.BReflection.Semilinear

