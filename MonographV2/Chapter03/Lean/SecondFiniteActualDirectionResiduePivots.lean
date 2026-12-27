import SecondFiniteActualSRCoordinates
import SecondFiniteActualChartCoordinates
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
  MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB IsDedekindDomain
noncomputable section
set_option maxHeartbeats 1500000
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
local instance (T:Type) [CommRing T] [Algebra ℚ T]:Algebra ℚ (DualNumber T):=secondDualRatAlgebra T

theorem secondFinite_actual_direction_residue_pivots (q:SecondActualPrime) (A B:PencilSource)
    (hA0:A≠0) (hB0:B≠0) (y:Fin 31→SecondFiniteInteger q) (u:Fin 10→SecondFiniteInteger q)
    (hy:∀ j:Fin 31,finiteDualScaleMap (eval₂RingHom (SecondFiniteInteger q).toSubring.subtype A) B
      (finiteScaleMonomial j.val (y j))=secondDualTargetLabels secondOriginalTargetLabels j)
    (hu:∀ j:Fin 10,finiteDualScaleMap (eval₂RingHom (SecondFiniteInteger q).toSubring.subtype A) B
        (finiteScaleMonomial (finiteLowFieldColor j) (u j))=finiteLowFieldValues secondOriginalDualRow
          (secondOriginalDualRow.x*hOf secondOriginalDualTarget (sectionT secondOriginalDualTarget {secondOriginalDualRow with x:=0})) j):
    let I:=SecondFiniteInteger q
    let E:=SecondFiniteResidue q
    letI : Algebra ℚ E:=((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
    let ρ:=IsLocalRing.residue I
    (A∈secondFiniteSmallDirection →
      ρ (u 0)-algebraMap ℚ E (3/8)*ρ (y 30)=1 ∨ ρ (u 3)=1 ∨ ρ (u 7)=1) ∧
    (B∈secondFiniteOtherDirection →
      ρ (u 1)-algebraMap ℚ E (3/8)*ρ (y 29)=1 ∨ ρ (u 4)=1 ∨ ρ (u 8)=1):=by
  dsimp only
  let I:=SecondFiniteInteger q
  let E:=SecondFiniteResidue q
  let _ : Algebra ℚ I:=((secondFiniteIntegralConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let _ : Algebra ℚ E:=((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let ρ:=IsLocalRing.residue I
  let α:I:=u 0-algebraMap ℚ I (3/8)*y 30
  let β:I:=u 1-algebraMap ℚ I (3/8)*y 29
  have hc:=secondFinite_actual_chart_coordinates q A B hA0 hB0 y u hy hu
  change (α:PencilSource)=actualSecondShiftedA/A ∧ (β:PencilSource)=secondFiniteShiftedB/B ∧ _ at hc
  obtain ⟨hf,hg⟩:=secondFinite_actual_fg_coordinates q A B hA0 hB0 u hu
  obtain ⟨hs,hr⟩:=secondFinite_actual_sr_coordinates q A B hA0 hB0 u hu
  have hunit (w:I) (hw:(w:PencilSource)=1):ρ w=1:=by
    have hw1:w=1:=Subtype.ext hw
    rw [hw1,map_one]
  constructor
  · intro hA
    classical
    simp [secondFiniteSmallDirection] at hA
    rcases hA with hA|hA|hA
    · left
      have h:ρ α=1:=hunit α (by rw [hc.1,←hA,div_self hA0])
      unfold α at h
      simpa only [map_sub,map_mul,map_algebra_rat] using h
    · right;left
      exact hunit _ (by rw [hf,←hA,div_self hA0])
    · right;right
      exact hunit _ (by rw [hs,←hA,div_self hA0])
  · intro hB
    classical
    simp [secondFiniteOtherDirection] at hB
    rcases hB with hB|hB|hB
    · left
      have h:ρ β=1:=hunit β (by rw [hc.2.1,←hB,div_self hB0])
      unfold β at h
      simpa only [map_sub,map_mul,map_algebra_rat] using h
    · right;left
      exact hunit _ (by rw [hg,←hB,div_self hB0])
    · right;right
      exact hunit _ (by rw [hr,←hB,div_self hB0])

#print axioms secondFinite_actual_direction_residue_pivots
end
end MultiplicationBudget.BReflection.Semilinear
