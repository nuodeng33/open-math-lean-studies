import SecondPoleLinkFarSquare

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

theorem far_at_zero (x u a b c d f s : K) (M : Γ) (hm : 0<M)
    (hx : v x<1) (hb : v b≤M) (hc : v c≤M) (hd : v d≤M) (hs : v s≤M)
    (h : a+x*b+x^2*c+x^3*d+f*u-x*s=0) : v (a+f*u)<M := by
  have aux (y : K) (hy : v y≤M) : v (x*y)<M := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left hy zero_le).trans_lt (mul_lt_of_lt_one_left hm hx)
  have hh := v.map_sub_lt (aux s hs) (aux _ (v.map_add_le hb
    (aux _ (v.map_add_le hc (aux d hd).le)).le))
  rw [show x*s-x*(b+x*(c+x*d))=a+f*u by linear_combination -h] at hh
  exact hh

#print axioms far_at_zero
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 2600000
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

theorem second_far_intercepts (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondFarFrame q A B) (hd : secondV q secondOriginalEvenRow.d≤1)
    (hx : secondV q secondOriginalEvenRow.x<1) (hf : secondV q secondOriginalEvenRow.f=secondV q A)
    (hH : secondV q secondFiniteActualH.snd=secondV q A*secondV q B) :
    let Y := secondOriginalDualTarget
    let T := sectionT Y secondOriginalDualRow
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let a := actualSecondShiftedA
    let b := secondFiniteShiftedB
    let J := secondFiniteActualH1.snd
    let H := secondFiniteActualH.snd
    let R := secondPureIntercept
    let c := (farCoeff (vOf Y T) (wOf Y T) R).snd
    v z.u≤1 ∧ v ((R.coeff 6).fst+z.f*z.u)<v A ∧ v ((R.coeff 5).snd+u.g*z.u)<v B ∧
    v (3*c+(24*J+72*(a*u.g+b*z.f)-12*(z.x*H))*z.u)<v A*v B := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  let J := secondFiniteActualH1.snd
  let H := secondFiniteActualH.snd
  let M := v A*v B
  have hp := zero_lt_one.trans_le F.big
  have hm := mul_pos F.pos hp
  have hA0 := (_root_.map_ne_zero v).mp F.pos.ne'
  have hB0 := (_root_.map_ne_zero v).mp hp.ne'
  obtain ⟨a₀,a₁,a₂,b₀,b₁,b₂,ha₀',hb₀',ha₀,ha₁,ha₂,_,hb₀,hb₁,hb₂,_,ha,hb⟩ :=
    second_cubic_read q A B hA0 hB0 F.small.le F.param F.big F.a F.b hd F.f F.g 0 A B
      (by rw [map_zero];exact zero_lt_one) F.pos hp F.small
      (by rw [map_zero,zero_mul];exact zero_le)
      (by rw [map_zero,zero_mul];exact zero_le) F.alpha F.beta
  have h8 : v (8:PencilSource)=1 := secondAdic_nat_unit q 8 (by decide)
  have h1 := far_at_zero v z.x z.u a₀ a₁ a₂ (-8*a) z.f z.s _ F.pos hx ha₁ ha₂
    (by rw [map_mul,v.map_neg,h8,one_mul];exact F.alpha) F.s ha
  have h2 := far_at_zero v z.x z.u b₀ b₁ b₂ (-8*b) u.g u.r _ hp hx hb₁ hb₂
    (by rw [map_mul,v.map_neg,h8,one_mul];exact F.beta) F.r hb
  have hu := v.map_sub_le h1.le ha₀
  rw [add_sub_cancel_left,map_mul,hf] at hu
  have hu' : v z.u≤1 := (mul_le_mul_iff_right₀ F.pos).mp (hu.trans (mul_one _).ge)
  rw [ha₀'] at h1
  rw [hb₀'] at h2
  obtain ⟨c₀,c₁,c₂,hc₀',_,hc₁,hc₂,hc⟩ := second_far_cube_read q A B F.bounds hd
  have hs : v (-120*(a*u.r+b*z.s))≤M := by
    rw [map_mul,v.map_neg,show v 120=1 from secondAdic_nat_unit q 120 (by decide),one_mul]
    apply v.map_add_le
    · rw [map_mul];exact mul_le_mul F.alpha F.r zero_le zero_le
    rw [map_mul,mul_comm];exact mul_le_mul F.s F.beta zero_le zero_le
  have h3 : v (1920*a*b-8*H)≤M := by
    apply v.map_sub_le
    · rw [mul_assoc,map_mul,show v 1920=1 from secondAdic_nat_unit q 1920 (by decide),one_mul,map_mul]
      exact mul_le_mul F.alpha F.beta zero_le zero_le
    rw [map_mul,h8,one_mul];exact hH.le
  have h4 := far_at_zero v z.x z.u c₀ c₁ c₂ (1920*a*b-8*H)
    (24*J+72*(a*u.g+b*z.f)-12*(z.x*H)) (-120*(a*u.r+b*z.s)) _ hm hx hc₁ hc₂ h3 hs
    (by linear_combination hc)
  rw [hc₀'] at h4
  exact ⟨hu',h1,h2,h4⟩

#print axioms second_far_intercepts


end
end MultiplicationBudget.BReflection.Semilinear

