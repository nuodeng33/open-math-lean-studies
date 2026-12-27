import SecondFiniteDirectionScales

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

/-- The original shifted scale maxima also dominate the original unshifted
D10 and D9: the additive shifts are precisely the true Y30 and Y29 labels.
Consequently the actual high-section and low-grade lemmas need no extra
hypotheses on five original input slots. The remaining x/u may be polar. -/
theorem secondFinite_actual_scale_inputs (q:SecondActualPrime)
    (hq:actualGood familyTwo familyTwo_special (family₂_sign_fixed _) q)
    (ha:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.a≤1)
    (hf:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.f≤1)
    (hs:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.s≤1):
    let V:=(actualSecondHeightOne q).valuation PencilSource
    ∃ A B:PencilSource,A≠0 ∧ B≠0 ∧ V A<1 ∧ V trueParam≤V A ∧ 1≤V B ∧
      V secondOriginalEvenRow.a≤V A ∧ V secondOriginalOddRow.b≤V B ∧
      V secondOriginalEvenRow.f≤V A ∧ V secondOriginalOddRow.g≤V B ∧
      V secondOriginalEvenRow.s≤V A ∧ V secondOriginalOddRow.r≤V B:=by
  classical
  dsimp only
  let V:=(actualSecondHeightOne q).valuation PencilSource
  obtain ⟨A,B,hA0,hB0,hA,hLam,hB,hsmall,hother⟩:=
    actual_second_finite_direction_scales q hq ha hf hs
  have hshiftA:V actualSecondShiftedA≤V A:=hsmall _ (by simp [secondFiniteSmallDirection])
  have hshiftB:V secondFiniteShiftedB≤V B:=hother _ (by simp [secondFiniteOtherDirection])
  have hy:V (secondOriginalTargetLabels (30:Fin 31))≤V A:=by
    rw [secondAdic_target_exact,show dst₂ (30:Fin 31)%2=1 by decide,pow_one]
    exact hLam
  have hw:V (secondOriginalTargetLabels (29:Fin 31))≤V B:=by
    rw [secondAdic_target_exact,show dst₂ (29:Fin 31)%2=0 by decide,pow_zero]
    exact hB
  have hrat:V (algebraMap ℚ PencilSource (3/8))≤1:=by
    rw [←MultiplicationBudget.BRowBridge.map_algebra_rat (baseEmbedding familyTwo familyTwo_injective) (3/8)]
    exact secondAdic_base_le_one q _
  have hyprod:V (algebraMap ℚ PencilSource (3/8)*secondOriginalTargetLabels (30:Fin 31))≤V A:=by
    rw [map_mul]
    simpa only [one_mul] using mul_le_mul hrat hy zero_le zero_le
  have hwprod:V (algebraMap ℚ PencilSource (3/8)*secondOriginalTargetLabels (29:Fin 31))≤V B:=by
    rw [map_mul]
    simpa only [one_mul] using mul_le_mul hrat hw zero_le zero_le
  have ha':V secondOriginalEvenRow.a≤V A:=by
    have H:=V.map_add_le hshiftA hyprod
    have E:actualSecondShiftedA+algebraMap ℚ PencilSource (3/8)*
      secondOriginalTargetLabels (30:Fin 31)=secondOriginalEvenRow.a:=by
      unfold actualSecondShiftedA
      exact sub_add_cancel _ _
    rwa [E] at H
  have hb':V secondOriginalOddRow.b≤V B:=by
    have H:=V.map_add_le hshiftB hwprod
    have E:secondFiniteShiftedB+algebraMap ℚ PencilSource (3/8)*
      secondOriginalTargetLabels (29:Fin 31)=secondOriginalOddRow.b:=by
      unfold secondFiniteShiftedB
      exact sub_add_cancel _ _
    rwa [E] at H
  exact ⟨A,B,hA0,hB0,hA,hLam,hB,ha',hb',
    hsmall _ (by simp [secondFiniteSmallDirection]),
    hother _ (by simp [secondFiniteOtherDirection]),
    hsmall _ (by simp [secondFiniteSmallDirection]),
    hother _ (by simp [secondFiniteOtherDirection])⟩

#print axioms secondFinite_actual_scale_inputs
end
end MultiplicationBudget.BReflection.Semilinear
