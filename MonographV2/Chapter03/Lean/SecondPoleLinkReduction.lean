import SecondPoleLinkTerminalThird
import SecondPoleLinkCubicProjection

/-! The seven low equations are extracted from the raw source rows. -/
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


theorem second_lower_projection (q : SecondActualPrime)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : secondV q secondOriginalEvenRow.t < secondV q secondOriginalEvenRow.c)
    (hhi : secondV q secondOriginalEvenRow.c < (secondV q secondOriginalEvenRow.t)^2)
    (hs : secondV q secondOriginalEvenRow.s ≤ secondV q secondOriginalEvenRow.t)
    (d : SecondMiddle q) (he : d.Normalized q) : d.LowerRows q := by
  have h7 := second_seventh_projection q ha hd hf ht hc hhi hs d he
  have h10 := second_tenth_projection q ha hd hf ht hc hhi hs d he
  exact ⟨second_fourth_projection q ha hd hf ht hc hhi hs d he,
    (second_fifth_projection q ha hd hf ht hc hs d he).2.2,
    (second_sixth_projection q ha hd hf ht hc hhi hs d he).2.2,h7,
    second_pair_projection q ha hd hf ht hc hhi hs d he 6 (by decide),
    second_pair_projection q ha hd hf ht hc hhi hs d he 5 (by decide),h10⟩

/-- The center is forced solely by the original prime, the compact
high variables and the specified open band. -/
theorem second_middle_center_actual (q : SecondActualPrime) (hq : secondGood q)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : secondV q secondOriginalEvenRow.t < secondV q secondOriginalEvenRow.c)
    (hhi : secondV q secondOriginalEvenRow.c < (secondV q secondOriginalEvenRow.t)^2)
    (hs : secondV q secondOriginalEvenRow.s ≤ secondV q secondOriginalEvenRow.t)
    (d : SecondMiddle q) (he : d.Normalized q) : d.AtCenter q := by
  have hlo := second_lower_projection q ha hd hf ht hc hhi hs d he
  have hu := second_cubic_projection q ha hd hf ht hc hhi hs d he hlo
  exact second_middle_center q hq ha hd d he hlo hu

/-- In either orientation the undecided second-pole case forces
vanishing of one of the unscaled pure reciprocal intercepts. -/
theorem second_middle_intercept (q : SecondActualPrime) (hq : secondGood q)
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : secondV q secondOriginalEvenRow.t < secondV q secondOriginalEvenRow.c)
    (hhi : secondV q secondOriginalEvenRow.c < (secondV q secondOriginalEvenRow.t)^2)
    (hs : secondV q secondOriginalEvenRow.s ≤ secondV q secondOriginalEvenRow.t) :
    let v := secondV q
    (v (secondPureIntercept.coeff 6).fst<v trueParam ∧
      v actualSecondShiftedA<v trueParam ∧ v secondOriginalEvenRow.f<v trueParam) ∨
    (v (secondPureIntercept.coeff 5).snd<1 ∧
      v secondFiniteShiftedB<1 ∧ v secondOriginalOddRow.g<1) := by
  obtain ⟨d,he⟩ := second_middle_exists q hq ha hd ht hc hhi
  have hcenter := second_middle_center_actual q hq ha hd hf ht hc hhi hs d he
  exact second_terminal_third q hq ha hd hf ht hc hhi hs d he hcenter

#print axioms second_lower_projection
#print axioms second_middle_center_actual
#print axioms second_middle_intercept

end
end MultiplicationBudget.BReflection.Semilinear

