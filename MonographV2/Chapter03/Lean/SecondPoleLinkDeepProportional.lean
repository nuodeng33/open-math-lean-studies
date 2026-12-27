import SecondPoleLinkDeepMixed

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


theorem second_top_high (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondTopFrame q A B) (hd : secondV q secondOriginalEvenRow.d≤1)
    (δ : PencilSource) (hδ : secondV q δ≤1)
    (hx : secondV q secondOriginalEvenRow.x≤secondV q δ) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let R := secondPureIntercept
    v ((R.coeff 6).fst+z.u*z.f)≤v δ*v A ∧
    v ((R.coeff 5).snd+z.u*u.g)≤v δ*v B ∧
    v (3*squareMixedIntercept.snd+z.u*deepEntry)≤v δ*(v A*v B) := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  let H := secondFiniteActualH.snd
  let M := v A*v B
  have hp := zero_lt_one.trans_le F.big
  have hA0 := (_root_.map_ne_zero v).mp F.pos.ne'
  have hB0 := (_root_.map_ne_zero v).mp hp.ne'
  obtain ⟨a₀,a₁,a₂,b₀,b₁,b₂,ha₀',hb₀',_,ha₁,ha₂,_,_,hb₁,hb₂,_,ha,hb⟩ :=
    second_cubic_read q A B hA0 hB0 F.small.le F.param F.big F.a F.b hd F.f F.g 0 A B
      (by rw [map_zero];exact zero_lt_one) F.pos hp F.small
      (by rw [map_zero,zero_mul];exact zero_le)
      (by rw [map_zero,zero_mul];exact zero_le) F.alpha F.beta
  have h8 : v (8:PencilSource)=1 := secondAdic_nat_unit q 8 (by decide)
  have h1 := deep_high v z.x δ z.u a₀ a₁ a₂ (-8*a) z.f z.s _ hx hδ ha₁ ha₂
    (by rw [map_mul,v.map_neg,h8,one_mul];exact F.alpha) F.s ha
  have h2 := deep_high v z.x δ z.u b₀ b₁ b₂ (-8*b) u.g u.r _ hx hδ hb₁ hb₂
    (by rw [map_mul,v.map_neg,h8,one_mul];exact F.beta) F.r hb
  rw [ha₀'] at h1
  rw [hb₀'] at h2
  obtain ⟨c₀,c₁,c₂,hc₀',_,hc₁,hc₂,hc'⟩ := second_far_cube_read q A B F hd
  have hs : v (-120*(a*u.r+b*z.s))≤M := by
    rw [map_mul,v.map_neg,show v 120=1 from secondAdic_nat_unit q 120 (by decide),one_mul]
    apply v.map_add_le
    · rw [map_mul];exact mul_le_mul F.alpha F.r zero_le zero_le
    rw [map_mul,mul_comm];exact mul_le_mul F.s F.beta zero_le zero_le
  have hH : v H≤M := by
    rw [show H=120*a*b+trueParam*secondN from second_normal_top]
    apply v.map_add_le
    · rw [mul_assoc,map_mul,show v 120=1 from secondAdic_nat_unit q 120 (by decide),one_mul,map_mul]
      exact mul_le_mul F.alpha F.beta zero_le zero_le
    rw [map_mul,(second_intermediate_units q).1,mul_one]
    exact F.param.trans (le_mul_of_one_le_right zero_le F.big)
  have h3 : v (1920*a*b-8*H)≤M := by
    apply v.map_sub_le
    · rw [mul_assoc,map_mul,show v 1920=1 from secondAdic_nat_unit q 1920 (by decide),one_mul,map_mul]
      exact mul_le_mul F.alpha F.beta zero_le zero_le
    rw [map_mul,h8,one_mul];exact hH
  change c₀+c₁*z.x+c₂*z.x^2+(1920*a*b-8*H)*z.x^3+deepEntry*z.u-
    z.x*(-120*(a*u.r+b*z.s))=0 at hc'
  have h4 := deep_high v z.x δ z.u c₀ c₁ c₂ (1920*a*b-8*H)
    deepEntry (-120*(a*u.r+b*z.s)) _ hx hδ hc₁ hc₂ h3 hs (by linear_combination hc')
  rw [hc₀'] at h4
  exact ⟨h1,h2,h4⟩

theorem second_deep_high (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondFarFrame q A B) (hd : secondV q secondOriginalEvenRow.d≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : (secondV q secondOriginalEvenRow.t)^2<secondV q secondOriginalEvenRow.c)
    (hx : secondV q secondOriginalEvenRow.x≤
      secondV q (secondOriginalEvenRow.t^2/secondOriginalEvenRow.c)) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let R := secondPureIntercept
    let δ := z.t^2/z.c
    v ((R.coeff 6).fst+z.u*z.f)≤v δ*v A ∧
    v ((R.coeff 5).snd+z.u*u.g)≤v δ*v B ∧
    v (3*squareMixedIntercept.snd+z.u*deepEntry)≤v δ*(v A*v B) := by
  have hδ : secondV q (secondOriginalEvenRow.t^2/secondOriginalEvenRow.c)≤1 := by
    rw [map_div₀,map_pow]
    exact (div_le_one₀ ((pow_pos (zero_lt_one.trans ht) 2).trans hc)).mpr hc.le
  exact second_top_high q A B F.bounds hd _ hδ hx

#print axioms second_top_high
#print axioms second_deep_high




theorem second_deep_pivot (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondFarFrame q A B)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : (secondV q secondOriginalEvenRow.t)^2<secondV q secondOriginalEvenRow.c) :
    let v := secondV q
    v (-8*actualSecondShiftedA)=v A ∨ v (-8*secondFiniteShiftedB)=v B ∨ v deepTop=v A*v B := by
  let v := secondV q
  let z := secondOriginalEvenRow
  have hδ : v (z.t^2/z.c)≤1 := by
    rw [map_div₀,map_pow]
    exact (div_le_one₀ ((pow_pos (zero_lt_one.trans ht) 2).trans hc)).mpr hc.le
  have h8 : v (8:PencilSource)=1 := secondAdic_nat_unit q 8 (by decide)
  change v (-8*actualSecondShiftedA)=v A ∨ v (-8*secondFiniteShiftedB)=v B ∨ v deepTop=v A*v B
  rw [map_mul,map_mul,v.map_neg,h8,one_mul,one_mul]
  rcases F.alpha.eq_or_lt with ha|ha
  · exact Or.inl ha
  rcases F.beta.eq_or_lt with hb|hb
  · exact Or.inr (Or.inl hb)
  right
  right
  obtain ⟨hA,hB⟩ := second_far_forced q A B F hδ
  have hn : v (8*(trueParam*secondN))=v A*v B := by
    rw [map_mul,h8,one_mul,map_mul,(second_intermediate_units q).1,hA ha,hB hb]
  have hp : v (-(192*actualSecondShiftedA*secondFiniteShiftedB))<v A*v B := by
    rw [v.map_neg,mul_assoc,map_mul,show v 192=1 from secondAdic_nat_unit q 192 (by decide),
      one_mul,map_mul]
    exact (mul_le_mul_of_nonneg_left hb.le zero_le).trans_lt
      (mul_lt_mul_of_pos_right ha (zero_lt_one.trans_le F.big))
  rw [deepTop,sub_eq_add_neg,v.map_add_eq_of_lt_left (hp.trans_eq hn.symm),hn]

theorem second_deep_proportion (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondFarFrame q A B) (hd : secondV q secondOriginalEvenRow.d≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : (secondV q secondOriginalEvenRow.t)^2<secondV q secondOriginalEvenRow.c)
    (hx : secondV q secondOriginalEvenRow.x≤
      secondV q (secondOriginalEvenRow.t^2/secondOriginalEvenRow.c)) :
    let v := secondV q
    let R := secondPureIntercept
    ∃ r : PencilSource, v r≤1 ∧
      v ((R.coeff 6).fst-r*(-8*actualSecondShiftedA))<v A ∧
      v ((R.coeff 5).snd-r*(-8*secondFiniteShiftedB))<v B ∧
      v (3*squareMixedIntercept.snd-r*deepTop)<v A*v B := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let R := secondPureIntercept
  let δ := z.t^2/z.c
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  let l := z.t*δ
  let w := z.u-2*z.t
  let M := v A*v B
  have htp := zero_lt_one.trans ht
  have hδ : 0<v δ := by
    rw [show δ=z.t^2/z.c from rfl,map_div₀,map_pow]
    exact div_pos (pow_pos htp 2) ((pow_pos htp 2).trans hc)
  have hδ' : v δ<1 := by
    rw [show δ=z.t^2/z.c from rfl,map_div₀,map_pow]
    exact (div_lt_one₀ ((pow_pos htp 2).trans hc)).mpr hc
  have hl : 0<v l := by rw [show l=z.t*δ from rfl,map_mul];exact mul_pos htp hδ
  have hp := zero_lt_one.trans_le F.big
  have hm := mul_pos F.pos hp
  have hA0 := (_root_.map_ne_zero v).mp F.pos.ne'
  have hB0 := (_root_.map_ne_zero v).mp hp.ne'
  obtain ⟨a₀,_,_,b₀,_,_,ha₀',hb₀',ha₀,_,_,_,hb₀,_⟩ :=
    second_cubic_read q A B hA0 hB0 F.small.le F.param F.big F.a F.b hd F.f F.g 0 A B
      (by rw [map_zero];exact zero_lt_one) F.pos hp F.small
      (by rw [map_zero,zero_mul];exact zero_le)
      (by rw [map_zero,zero_mul];exact zero_le) F.alpha F.beta
  obtain ⟨c₀,_,_,hc₀',hc₀,_⟩ := second_far_cube_read q A B F.bounds hd
  rw [ha₀'] at ha₀
  rw [hb₀'] at hb₀
  rw [hc₀'] at hc₀
  obtain ⟨ha,hb,hc'⟩ := second_deep_high q A B F hd ht hc hx
  obtain ⟨ha',hb'⟩ := second_deep_pure_low q A B F hd ht hc
  have h₁ := deep_difference v z.t δ (R.coeff 6).fst (-8*a) z.f z.u _ ht hδ F.pos ha' ha
  have h₂ := deep_difference v z.t δ (R.coeff 5).snd (-8*b) u.g z.u _ ht hδ hp hb' hb
  have h₃ := deep_difference v z.t δ (3*squareMixedIntercept.snd) deepTop deepEntry z.u M ht hδ hm
    (second_deep_mixed_low q A B F hd ht hc) hc'
  have hx₁ := ha.trans_lt (mul_lt_of_lt_one_left F.pos hδ')
  have hx₂ := hb.trans_lt (mul_lt_of_lt_one_left hp hδ')
  have hx₃ := hc'.trans_lt (mul_lt_of_lt_one_left hm hδ')
  have hr : w≠0 ∧ v (z.u*l/w)≤1 := by
    rcases second_deep_pivot q A B F ht hc with h|h|h
    · exact deep_ratio v z.u w l z.f (R.coeff 6).fst (-8*a) _ hl F.pos ha₀ h hx₁ h₁
    · exact deep_ratio v z.u w l u.g (R.coeff 5).snd (-8*b) _ hl hp hb₀ h hx₂ h₂
    exact deep_ratio v z.u w l deepEntry (3*squareMixedIntercept.snd) deepTop M hl hm hc₀ h hx₃ h₃
  exact ⟨z.u*l/w,hr.2,
    deep_proportional v z.u w l z.f (R.coeff 6).fst (-8*a) _ hl hr.1 hr.2 hx₁ h₁,
    deep_proportional v z.u w l u.g (R.coeff 5).snd (-8*b) _ hl hr.1 hr.2 hx₂ h₂,
    deep_proportional v z.u w l deepEntry (3*squareMixedIntercept.snd) deepTop M hl hr.1 hr.2 hx₃ h₃⟩

#print axioms second_deep_pivot
#print axioms second_deep_proportion


end
end MultiplicationBudget.BReflection.Semilinear
