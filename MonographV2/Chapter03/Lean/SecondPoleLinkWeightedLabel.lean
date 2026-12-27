import SecondPoleLinkWeightedGrade
import SecondPoleLinkSourceRank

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


theorem second_weighted_label (S : Subring PencilSource) (A B : PencilSource)
    (ht : A≠0) (hm : A∈S) (j : Fin 31) :
    (weightedGrade S A B ht hm).pure j.val (secondOriginalDualTarget.coeff j.val) ↔
    (match j.val%4 with
      | 0 => secondTrueY j ∈ S
      | 1 => secondTrueY j/B ∈ S
      | 2 => secondTrueY j*trueParam/A ∈ S
      | _ => secondTrueY j*trueParam/B/A ∈ S) := by
  rw [second_dual_ground]
  change sourceColor S A j.val (oddDivide B (secondDualTargetLabels secondOriginalTargetLabels j)) ↔ _
  have h : j.val%4=0 ∨ j.val%4=1 ∨ j.val%4=2 ∨ j.val%4=3 := by omega
  rcases h with h|h|h|h
  · have h₁ : j.val%2=0 := by omega
    have h₂ : dst₂ j%2=0 := by unfold dst₂;omega
    simp only [sourceColor,h,secondDualTargetLabels,h₁]
    change ((0:PencilSource)/B=0 ∧ secondOriginalTargetLabels j∈S) ↔
      secondTrueY j∈S
    rw [zero_div,and_iff_right rfl,secondOriginalTargetLabels,scale,h₂,pow_zero,mul_one]
  · have h₁ : j.val%2≠0 := by omega
    have h₂ : dst₂ j%2=0 := by unfold dst₂;omega
    simp only [sourceColor,h,secondDualTargetLabels,h₁]
    change ((0:PencilSource)=0 ∧ secondOriginalTargetLabels j/B∈S) ↔
      secondTrueY j/B∈S
    rw [and_iff_right rfl,secondOriginalTargetLabels,scale,h₂,pow_zero,mul_one]
  · have h₁ : j.val%2=0 := by omega
    have h₂ : dst₂ j%2=1 := by unfold dst₂;omega
    simp only [sourceColor,h,secondDualTargetLabels,h₁]
    change ((0:PencilSource)/B=0 ∧ secondOriginalTargetLabels j/A∈S) ↔
      secondTrueY j*trueParam/A∈S
    rw [zero_div,and_iff_right rfl,secondOriginalTargetLabels,scale,h₂,pow_one]
  · have h₁ : j.val%2≠0 := by omega
    have h₂ : dst₂ j%2=1 := by unfold dst₂;omega
    simp only [sourceColor,h,secondDualTargetLabels,h₁]
    change ((0:PencilSource)=0 ∧ secondOriginalTargetLabels j/B/A∈S) ↔
      secondTrueY j*trueParam/B/A∈S
    rw [and_iff_right rfl,secondOriginalTargetLabels,scale,h₂,pow_one]

theorem secondGenerated_inv (q : SecondActualPrime) (K : IntermediateField ℚ (secondK q))
    (x : PencilSource) (hx : x∈secondGenerated q K) (hu : secondV q x=1) :
    x⁻¹∈secondGenerated q K := by
  let i := primeToField (secondIdeal q)
  let v := secondV q
  let ρ := takeResidue i
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ y, (∃ a, i a=y) ↔ v y≤1 := second_scalar_local_iff q
  have h0 := (_root_.map_ne_zero v).mp (hu.trans_ne one_ne_zero)
  have hx' : v x⁻¹≤1 := by rw [map_inv₀,hu,inv_one]
  have h := take_mul v i hi hv x x⁻¹ hu.le hx'
  rw [mul_inv_cancel₀ h0,take_one i hi] at h
  have he : ρ x⁻¹=(ρ x)⁻¹ := eq_inv_of_mul_eq_one_right h.symm
  refine (secondGenerated_iff q K _).mpr ⟨hx',?_⟩
  change ρ x⁻¹∈K
  rw [he]
  exact K.inv_mem ((secondGenerated_iff q K x).mp hx).2

#print axioms second_weighted_label
#print axioms secondGenerated_inv

end
end MultiplicationBudget.BReflection.Semilinear

