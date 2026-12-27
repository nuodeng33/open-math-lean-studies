import SecondFiniteActualScaleInputs
import SecondFiniteActualHighBounds
import SecondFinitePoleValuation
import SecondActualMixedTop

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

local instance : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource := .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance : IsDedekindDomain C₂ := IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance : IsFractionRing C₂ PencilSource := integralClosure.isFractionRing_of_finite_extension PencilField PencilSource

/-- Original finite/constant x-pole branch has actual two direction scales
and a bounded normalized eta. The exact reciprocal E0 simultaneously
forces H and eta−6h1 to vanish after residue; no assumption on u. -/
theorem secondFinite_actual_pole_eta (q:SecondActualPrime)
    (hq:actualGood familyTwo familyTwo_special (family₂_sign_fixed _) q)
    (ha:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.a≤1)
    (hf:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.f≤1)
    (hd:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.d≤1)
    (hs:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.s≤1)
    (hx:1<(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.x):
    let V:=(actualSecondHeightOne q).valuation PencilSource
    ∃ A B:PencilSource,A≠0 ∧ B≠0 ∧ V A<1 ∧ V trueParam≤V A ∧ 1≤V B ∧
      V secondOriginalEvenRow.a≤V A ∧ V secondOriginalOddRow.b≤V B ∧
      V secondOriginalEvenRow.f≤V A ∧ V secondOriginalOddRow.g≤V B ∧
      V secondOriginalEvenRow.s≤V A ∧ V secondOriginalOddRow.r≤V B ∧
      V (secondFiniteActualH0.snd/(A*B))≤1 ∧
      V (secondFiniteActualH1.snd/(A*B))≤1 ∧
      V (secondOriginalEvenRow.x*secondFiniteActualH.snd/(A*B))≤1 ∧
      V (secondFiniteActualH.snd/(A*B))<1 ∧
      V (secondOriginalEvenRow.x*secondFiniteActualH.snd/(A*B)-6*(secondFiniteActualH1.snd/(A*B)))<1:=by
  dsimp only
  let V:=(actualSecondHeightOne q).valuation PencilSource
  obtain ⟨A,B,hA0,hB0,hA,hLam,hB,haa,hbb,hff,hgg,hss,hrr⟩:=
    secondFinite_actual_scale_inputs q hq ha hf hs
  obtain ⟨h0,h1⟩:=secondFinite_actual_high_bounds q A B hA.le hLam hB haa hbb hd hff hgg
  have h0':V (secondFiniteActualH0.snd/(A*B))≤1:=by
    rw [map_div₀,map_mul]
    exact div_le_one_of_le₀ h0 zero_le
  have h1':V (secondFiniteActualH1.snd/(A*B))≤1:=by
    rw [map_div₀,map_mul]
    exact div_le_one_of_le₀ h1 zero_le
  have h6:V (6:PencilSource)≤1:=(secondAdic_nat_unit q 6 (by decide)).le
  obtain ⟨he,hH,he1⟩:=second_finite_pole_eta V secondOriginalEvenRow.x
    secondFiniteActualH.snd secondFiniteActualH0.snd secondFiniteActualH1.snd (A*B)
    (mul_ne_zero hA0 hB0) hx h6 h0' h1' secondFiniteActual_high_zero
  exact ⟨A,B,hA0,hB0,hA,hLam,hB,haa,hbb,hff,hgg,hss,hrr,h0',h1',he,hH,he1⟩

#print axioms secondFinite_actual_pole_eta
end
end MultiplicationBudget.BReflection.Semilinear
