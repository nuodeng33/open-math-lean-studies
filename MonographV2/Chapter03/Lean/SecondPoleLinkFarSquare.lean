import SecondPoleLinkFarInput
import SecondPoleLinkFarSlope
import SecondPoleLinkFarCollapse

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


open MultiplicationBudget.PencilTwist.Terminal SecondPole

/-- A good prime exactly on the square threshold retains both directions
and the x-coordinate has zero residue. -/
theorem second_far_square (q : SecondActualPrime) (hq : secondGood q)
    (A B : PencilSource) (F : SecondFarFrame q A B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : (secondV q secondOriginalEvenRow.t)^2=secondV q secondOriginalEvenRow.c) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let a := actualSecondShiftedA
    let b := secondFiniteShiftedB
    let M := v A*v B
    v A=v trueParam ∧ v B=1 ∧ v a=v A ∧ v b=v B ∧ v z.f=v A ∧
    v secondFiniteActualH.snd=M ∧ v z.x<1 ∧
    v secondFiniteActualH0.snd<M ∧ v (trueParam*secondN-264*a*b)<M := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let δ := z.t^2/z.c
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  let M := v A*v B
  let H := secondFiniteActualH.snd
  let J := secondFiniteActualH1.snd
  let K := secondFiniteActualH0.snd
  have hp := zero_lt_one.trans_le F.big
  have hm : 0<M := mul_pos F.pos hp
  have hc0 := (pow_pos (zero_lt_one.trans ht) 2).trans_eq hc
  have hδ : v δ=1 := by rw [show δ=z.t^2/z.c from rfl,map_div₀,map_pow,hc,div_self hc0.ne']
  have h2 : v (2:PencilSource)=1 := secondAdic_nat_unit q 2 (by decide)
  have h6 : v (6:PencilSource)=1 := secondAdic_nat_unit q 6 (by decide)
  have h8 : v (8:PencilSource)=1 := secondAdic_nat_unit q 8 (by decide)
  have h264 : v (264:PencilSource)=1 := secondAdic_nat_unit q 264 (by decide)
  have h384 : v (384:PencilSource)=1 := secondAdic_nat_unit q 384 (by decide)
  have hη : v (z.x*H)<M := F.eta
  obtain ⟨hj,hk⟩ := second_far_rows q A B F hd ht hc.le
  have hOpp : v H<M → v (a*b)=M := second_far_nonzero q hq A B F hd ht hc.le
  have hx : v z.x≤1 := by
    by_contra! hx
    obtain ⟨ha,hb,hmix⟩ := second_far_infinity q A B F.bounds hd hx
    have hsmall := far_product v a b z.f u.g z.x H J (z.u/z.x^3) δ _ _
      h2 h6 h8 (secondAdic_nat_unit q 3072 (by decide)) F.alpha F.beta hx hδ hη hj F.eighth ha hb hmix
    rw [map_mul] at hη
    exact hsmall.ne (hOpp ((le_mul_of_one_le_left zero_le hx.le).trans_lt hη))
  obtain ⟨hK,hH⟩ := far_constant v z.x δ a b H J K M h6 hx hδ.le hη hj hk secondFiniteActual_high_zero
  rw [show δ*(δ*H-384*δ*a*b)=δ*(δ*(H-384*(a*b))) by ring,
    map_mul,hδ,one_mul,map_mul,hδ,one_mul] at hH
  have hab₀ : v (a*b)≤M := by rw [map_mul];exact mul_le_mul F.alpha F.beta zero_le zero_le
  have hab : v (a*b)=M := hab₀.eq_or_lt.resolve_right (by
    intro h
    have h' : v (384*(a*b))<M := by rw [map_mul,h384,one_mul];exact h
    have h'' := v.map_add_lt hH h'
    rw [sub_add_cancel] at h''
    exact h.ne (hOpp h''))
  have h₀ : v (384*(a*b))=M := by rw [map_mul,h384,one_mul,hab]
  have hH' : v H=M := by
    have h := v.map_add_eq_of_lt_left (hH.trans_eq h₀.symm)
    rw [show 384*(a*b)+(H-384*(a*b))=H by ring,h₀] at h
    exact h
  have hX : v z.x<1 := by
    rw [map_mul,hH'] at hη
    exact (mul_lt_mul_iff_left₀ hm).mp (hη.trans_eq (one_mul M).symm)
  have hN : v (trueParam*secondN-264*a*b)<M := by
    rw [show trueParam*secondN-264*a*b=H-384*(a*b) by
      unfold H a b;rw [second_normal_top];ring]
    exact hH
  have h₁ : v (264*a*b)=M := by rw [mul_assoc,map_mul,h264,one_mul,hab]
  have hParam : v trueParam=M := by
    have h := v.map_add_eq_of_lt_left (hN.trans_eq h₁.symm)
    rw [show 264*a*b+(trueParam*secondN-264*a*b)=trueParam*secondN by ring,h₁,
      map_mul,(second_intermediate_units q).1,mul_one] at h
    exact h
  have hB : v B=1 := (F.big.eq_or_lt.resolve_right (by
    intro h
    exact Eq.not_lt hParam (F.param.trans_lt (lt_mul_of_one_lt_right F.pos h)))).symm
  have hA : v A=v trueParam := by rw [hParam];unfold M;rw [hB,mul_one]
  rw [map_mul] at hab
  have ha : v a=v A := F.alpha.eq_or_lt.resolve_right (by
    intro h
    exact Eq.not_lt hab ((mul_le_mul_of_nonneg_left F.beta zero_le).trans_lt (mul_lt_mul_of_pos_right h hp)))
  have hb : v b=v B := F.beta.eq_or_lt.resolve_right (by
    intro h
    exact Eq.not_lt hab ((mul_le_mul_of_nonneg_right F.alpha zero_le).trans_lt
      (mul_lt_mul_of_pos_left h F.pos)))
  have hf : v z.f=v A := F.f.eq_or_lt.resolve_right (by
    intro h
    have h' : v (2*z.f)<v A := by rw [map_mul,h2,one_mul];exact h
    have h'' := v.map_sub_lt F.eighth h'
    change v (8*δ*a+2*z.f-2*z.f)<v A at h''
    rw [add_sub_cancel_right,map_mul,map_mul,h8,hδ,ha,one_mul,one_mul] at h''
    exact h''.false)
  exact ⟨hA,hB,ha,hb,hf,hH',hX,hK,hN⟩

#print axioms second_far_square


end
end MultiplicationBudget.BReflection.Semilinear

