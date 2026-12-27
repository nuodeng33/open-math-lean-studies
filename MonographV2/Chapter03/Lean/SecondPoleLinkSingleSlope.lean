import SecondPoleLinkResidue

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1400000
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

theorem single_slope (a b z w y J d m Y c₁ c₂ : F) (A B : Γ)
    (h4 : v 4=1) (h512 : v 512=1) (h1280 : v 1280=1) (h140 : v 140=1)
    (h12800 : v 12800=1) (h4800 : v 4800=1) (h1800 : v 1800=1)
    (hA : A<1) (hB : 1≤B) (ha : v a≤A) (hb : v b≤B)
    (hz : v z≤A) (hw : v w=1) (hy : v y=1) (hY : v Y≤1)
    (hJ : v J<A*B) (hz' : v z<A*B)
    (h : 512*(J+a*c₂+b*z*c₁)=4*a*b*slopeMain a d y m z+z*Y+1280*a^3*w-140*b*z^3*y^3) :
    v (a*c₂+b*z*c₁-a*b*(45*m-120*d))<A*B := by
  have hp := zero_le.trans_lt hJ
  have hpa : 0<A := pos_of_mul_pos_left hp zero_le
  have hpb := zero_lt_one.trans_le hB
  have hpow (u : F) (hu : v u≤A) : v (u^3)<A := by
    rw [map_pow,pow_succ,pow_two]
    exact (mul_le_of_le_one_right zero_le (hu.trans hA.le)).trans_lt
      ((mul_le_mul_of_nonneg_right hu zero_le).trans_lt
        (mul_lt_of_lt_one_right hpa (hu.trans_lt hA)))

  let D := 12800*a^2+4800*a*z*y-1800*z^2*y^2
  have hD : v D<1 := by
    have ha' := ha.trans_lt hA
    have hz₀ := hz.trans_lt hA
    apply v.map_sub_lt
    · apply v.map_add_lt
      · rw [map_mul,h12800,one_mul,map_pow,pow_two]
        exact (mul_le_of_le_one_left zero_le ha'.le).trans_lt ha'
      rw [map_mul,map_mul,map_mul,h4800,one_mul,hy,mul_one]
      exact (mul_le_of_le_one_left zero_le ha'.le).trans_lt hz₀
    rw [map_mul,map_mul,h1800,one_mul,map_pow v y,hy,one_pow,mul_one,map_pow,pow_two]
    exact (mul_le_of_le_one_left zero_le hz₀.le).trans_lt hz₀
  have h₁ : v (4*a*b*D)<A*B := by
    rw [map_mul,map_mul,map_mul,h4,one_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul ha hb zero_le zero_le) zero_le).trans_lt
      (mul_lt_of_lt_one_right hp hD)
  have h₂ : v (z*Y)<A*B := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le hY).trans_lt hz'
  have h₃ : v (1280*a^3*w)<A*B := by
    rw [map_mul,map_mul,h1280,hw,one_mul,mul_one]
    exact (hpow _ ha).trans_le (le_mul_of_one_le_right zero_le hB)
  have h₄ : v (140*b*z^3*y^3)<A*B := by
    rw [map_mul,map_mul,map_mul,h140,map_pow v y,hy,one_pow,mul_one,one_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left hb zero_le).trans_lt (mul_lt_mul_of_pos_right (hpow _ hz) hpb)
  have h' := v.map_sub_lt (v.map_add_lt (v.map_add_lt h₁ h₂) h₃) h₄

  have h5 : v (512*J)<A*B := by rw [map_mul,h512,one_mul];exact hJ
  have h6 := v.map_sub_lt h' h5
  rw [show 4*a*b*D+z*Y+1280*a^3*w-140*b*z^3*y^3-512*J=
    512*(a*c₂+b*z*c₁-a*b*(45*m-120*d)) by
      unfold slopeMain at h
      unfold D
      linear_combination -h,map_mul,h512,one_mul] at h6
  exact h6

#print axioms single_slope
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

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


theorem second_single_slope (q : SecondActualPrime) (hq : secondGood q)
    (A B : PencilSource)
    (ha : secondV q secondOriginalEvenRow.a≤1) (hd : secondV q secondOriginalEvenRow.d≤1)
    (hA : secondV q A<1) (hB : 1≤secondV q B)
    (hα : secondV q actualSecondShiftedA≤secondV q A)
    (hβ : secondV q secondFiniteShiftedB≤secondV q B)
    (hz : secondV q trueParam≤secondV q A)
    (hz' : secondV q trueParam<secondV q A*secondV q B)
    (hJ : secondV q secondFiniteActualH1.snd<secondV q A*secondV q B) :
    let y := secondTrueY
    let a := actualSecondShiftedA
    let b := secondFiniteShiftedB
    secondV q (a*Q y true+b*trueParam*Q y false-a*b*(45*y 28-120*secondOriginalEvenRow.d))<
      secondV q A*secondV q B := by
  obtain ⟨_,n,_,hn⟩ := second_slope_integral q hq ha hd
  exact single_slope (secondV q) actualSecondShiftedA secondFiniteShiftedB trueParam
    (secondTrueY 29) (secondTrueY 30) secondFiniteActualH1.snd secondOriginalEvenRow.d
    (secondTrueY 28) secondRest (Q secondTrueY false) (Q secondTrueY true) _ _
    (secondAdic_nat_unit q 4 (by decide))
    (secondAdic_nat_unit q 512 (by decide))
    (secondAdic_nat_unit q 1280 (by decide))
    (secondAdic_nat_unit q 140 (by decide))
    (secondAdic_nat_unit q 12800 (by decide))
    (secondAdic_nat_unit q 4800 (by decide))
    (secondAdic_nat_unit q 1800 (by decide))
    hA hB hα hβ hz (secondAdic_trueLabels_unit q 29) (secondAdic_trueLabels_unit q 30)
    ((second_scalar_local_iff q _).mp ⟨n,hn⟩) hJ hz' second_slope_split

#print axioms second_single_slope

end
end MultiplicationBudget.BReflection.Semilinear

