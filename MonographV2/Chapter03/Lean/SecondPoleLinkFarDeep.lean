import SecondPoleLinkFarSlope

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

/-- Beyond the threshold all four pure lower coordinates and both
mixed coefficients vanish in their respective residue directions. -/
theorem second_far_deep (q : SecondActualPrime)
    (A B : PencilSource) (F : SecondFarFrame q A B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : (secondV q secondOriginalEvenRow.t)^2<secondV q secondOriginalEvenRow.c) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let M := v A*v B
    v z.f<v A ∧ v u.g<v B ∧ v z.s<v A ∧ v u.r<v B ∧
    v secondFiniteActualH0.snd<M ∧ v secondFiniteActualH1.snd<M := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  let δ := z.t^2/z.c
  let σ := z.c/z.t^2
  let H := secondFiniteActualH.snd
  let J := secondFiniteActualH1.snd
  let M := v A*v B
  have hp := zero_lt_one.trans_le F.big
  have hm : 0<M := mul_pos F.pos hp
  have htp := zero_lt_one.trans ht
  have hc0 := (pow_pos htp 2).trans hc
  have ht' : z.t≠0 := (_root_.map_ne_zero v).mp htp.ne'
  have hc' : z.c≠0 := (_root_.map_ne_zero v).mp hc0.ne'
  have hδ : v δ<1 := by
    rw [show δ=z.t^2/z.c from rfl,map_div₀,map_pow]
    exact (div_lt_one₀ hc0).mpr hc
  have hσ : δ*σ=1 := by unfold δ σ;field_simp
  have small (x y : PencilSource) (hy : 0<v y) (hx : v x≤v y) : v (δ*x)<v y := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left hx zero_le).trans_lt (mul_lt_of_lt_one_left hy hδ)
  have h2 : v (2:PencilSource)=1 := secondAdic_nat_unit q 2 (by decide)
  have h6 : v (6:PencilSource)=1 := secondAdic_nat_unit q 6 (by decide)
  have h8 : v (8:PencilSource)=1 := secondAdic_nat_unit q 8 (by decide)
  have pair (x f y : PencilSource) (hy : 0<v y) (hx : v x≤v y) (h : v (8*δ*x+2*f)<v y) :
      v f<v y := by
    have h' : v (8*δ*x)<v y := by rw [mul_assoc,map_mul,h8,one_mul];exact small x y hy hx
    have hh := v.map_sub_lt h h'
    rwa [add_sub_cancel_left,map_mul,h2,one_mul] at hh
  have hs := small (σ*z.s) A F.pos F.scaledS
  have hr := small (σ*u.r) B hp F.scaledR
  rw [←mul_assoc,hσ,one_mul] at hs hr
  refine ⟨pair a z.f A F.pos F.alpha F.eighth,pair b u.g B hp F.beta F.ninth,hs,hr,?_⟩
  obtain ⟨hj,hk⟩ := second_far_rows q A B F hd ht hc.le
  have hH : v H≤M := by
    rw [show H=120*a*b+trueParam*secondN from second_normal_top]
    apply v.map_add_le
    · rw [mul_assoc,map_mul,show v 120=1 from secondAdic_nat_unit q 120 (by decide),one_mul,map_mul]
      exact mul_le_mul F.alpha F.beta zero_le zero_le
    rw [map_mul,(second_intermediate_units q).1,mul_one]
    exact F.param.trans (le_mul_of_one_le_right zero_le F.big)
  have hδH : v (δ*H)<M := by
    rw [map_mul];exact (mul_le_mul_of_nonneg_left hH zero_le).trans_lt (mul_lt_of_lt_one_left hm hδ)
  have hJ := v.map_sub_lt hδH hj
  rw [sub_sub_cancel,map_mul,h6,one_mul] at hJ
  have h' : v (64*δ*a*b)<M := by
    rw [mul_assoc 64 δ a,map_mul,map_mul,show v 64=1 from secondAdic_nat_unit q 64 (by decide),one_mul]
    exact (mul_le_mul_of_nonneg_left F.beta zero_le).trans_lt
      (mul_lt_mul_of_pos_right (small a A F.pos F.alpha) hp)
  have h'' : v (δ*(J-64*δ*a*b))<M := by
    rw [map_mul];exact (mul_le_of_le_one_left zero_le hδ.le).trans_lt (v.map_sub_lt hJ h')
  have hK := v.map_sub_lt hk h''
  rw [add_sub_cancel_left] at hK
  exact ⟨hK,hJ⟩

#print axioms second_far_deep


end
end MultiplicationBudget.BReflection.Semilinear

