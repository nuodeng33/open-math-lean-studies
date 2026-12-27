import SecondActualDirectionScales
import SecondActualHighSign

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000
set_option linter.style.haveILetI false

local instance : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource := .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance : IsDedekindDomain C₂ := IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance : IsFractionRing C₂ PencilSource := integralClosure.isFractionRing_of_finite_extension PencilField PencilSource

/-- The actual first direction's normalized D10/F/s slots. Unlike
SecondActualDirectionScales, no integrality of x,u nor all 21 raw even
coordinates is required; this is the precise finite/constant branch. -/
def secondFiniteSmallDirection : Finset PencilSource := by
  classical
  exact {actualSecondShiftedA,secondOriginalEvenRow.f,secondOriginalEvenRow.s}

/-- The actual second direction retains Y29, not the specialized value 24. -/
def secondFiniteShiftedB : PencilSource :=
  secondOriginalOddRow.b-algebraMap ℚ PencilSource (3/8)*secondOriginalTargetLabels (29:Fin 31)

def secondFiniteOtherDirection : Finset PencilSource := by
  classical
  exact {secondFiniteShiftedB,secondOriginalOddRow.g,secondOriginalOddRow.r}

/-- The original two directions admit scales realized in the true field,
even when x or u is polar. Both label factors have integral quotients;
the first chosen scale is strictly small. -/
theorem actual_second_finite_direction_scales (q:SecondActualPrime)
    (hq:actualGood familyTwo familyTwo_special (family₂_sign_fixed _) q)
    (ha:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.a≤1)
    (hf:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.f≤1)
    (hs:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.s≤1):
    let V:=(actualSecondHeightOne q).valuation PencilSource
    ∃ A B:PencilSource,A≠0 ∧ B≠0 ∧ V A<1 ∧
      V trueParam≤V A ∧ 1≤V B ∧
      (∀ x∈secondFiniteSmallDirection,V x≤V A) ∧
      (∀ x∈secondFiniteOtherDirection,V x≤V B) := by
  classical
  dsimp only
  let V:=(actualSecondHeightOne q).valuation PencilSource
  have hparam:trueParam≠0:=by
    unfold trueParam
    intro h
    exact X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (h.trans (map_zero _).symm))
  obtain ⟨A,hA,hA0,hAl,hAm⟩:=
    exists_realizing_value_max V trueParam hparam secondFiniteSmallDirection
  obtain ⟨B,_,hB0,hBl,hBm⟩:=
    exists_realizing_value_max V 1 one_ne_zero secondFiniteOtherDirection
  have hsmall:V A<1:=by
    simp [secondFiniteSmallDirection] at hA
    rcases hA with h|h|h|h
    · rw [h]; exact secondAdic_trueParam_small q
    · rw [h]; exact actualSecondShiftedA_small q hq ha
    · rw [h]; exact (actualSecondHigh_a_f_small q hq ha hf).2
    · rw [h]; exact actualSecond_s_small q hq hs
  exact ⟨A,B,hA0,hB0,hsmall,hAl,by simpa only [map_one] using hBl,hAm,hBm⟩

#print axioms actual_second_finite_direction_scales
end
end MultiplicationBudget.BReflection.Semilinear
