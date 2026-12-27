import SecondPoleLinkFarDeep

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


theorem second_deep_eta (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondFarFrame q A B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : (secondV q secondOriginalEvenRow.t)^2<secondV q secondOriginalEvenRow.c) :
    let v := secondV q
    let z := secondOriginalEvenRow
    v (z.t*(z.x*secondFiniteActualH.snd)) < v (z.t^2/z.c)*(v A*v B) := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let H := secondFiniteActualH.snd
  let M := v A*v B
  have hp := zero_lt_one.trans_le F.big
  have hm : 0<M := mul_pos F.pos hp
  have hA0 := (_root_.map_ne_zero v).mp F.pos.ne'
  have hB0 := (_root_.map_ne_zero v).mp hp.ne'
  have htp := zero_lt_one.trans ht
  have hcp := (pow_pos htp 2).trans hc
  obtain ⟨h,l,e,hh,hl,hξ,hrow⟩ := second_actual_fourth q A B hA0 hB0 F.small.le F.param
    F.big F.a F.b hd F.f F.g
  have hk := (second_far_deep q A B F hd ht hc).2.2.2.2.1
  have h₂ : v (2:PencilSource)=1 := secondAdic_nat_unit q 2 (by decide)
  have h₃ : v (3:PencilSource)=1 := secondAdic_nat_unit q 3 (by decide)
  have h' : v (h+z.s*l+2*z.s*u.r)≤M := by
    apply v.map_add_le
    · apply v.map_add_le hh
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (F.s.trans F.small.le)).trans hl
    rw [map_mul,map_mul,h₂,one_mul]
    exact mul_le_mul F.s F.r zero_le zero_le
  have h'' : v (z.c*e)<v z.t*M := by
    rw [show z.c*e=h+z.s*l+2*z.s*u.r-z.t*secondFiniteActualH0.snd by linear_combination hrow]
    refine v.map_sub_lt (h'.trans_lt (lt_mul_of_one_lt_left hm ht)) ?_
    rw [map_mul]
    exact mul_lt_mul_of_pos_left hk htp
  change v (z.t*(z.x*H))<v (z.t^2/z.c)*M
  change z.x*H=3*e at hξ
  rw [hξ,map_mul,map_mul,h₃,one_mul,map_div₀,map_pow,div_mul_eq_mul_div,lt_div_iff₀ hcp,
    pow_two,mul_assoc,mul_assoc (v z.t) (v z.t) M,mul_comm (v e),←map_mul]
  exact mul_lt_mul_of_pos_left h'' htp

theorem second_deep_x (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondFarFrame q A B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : (secondV q secondOriginalEvenRow.t)^2<secondV q secondOriginalEvenRow.c)
    (hH : secondV q secondFiniteActualH.snd=secondV q A*secondV q B) :
    let v := secondV q
    let z := secondOriginalEvenRow
    v z.x < v (z.t^2/z.c) := by
  have h := second_deep_eta q A B F hd ht hc
  dsimp only at h ⊢
  rw [map_mul,map_mul,hH] at h
  exact (mul_lt_mul_iff_left₀ (mul_pos F.pos (zero_lt_one.trans_le F.big))).mp
    ((le_mul_of_one_le_left zero_le ht.le).trans_lt h)

#print axioms second_deep_eta
#print axioms second_deep_x


end
end MultiplicationBudget.BReflection.Semilinear

