import SecondPoleLinkPrime
import SecondPoleLinkBase
import SecondFiniteOriginalResidueLabels
import SecondActualHighSign
import SecondPoleLinkJoint

/-! Project the actual row bounds back to all 21 first-even raw coordinates.
Reduce the full mixed normalization in the actual residue. -/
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


theorem second_raw_ordinary_small (q : SecondActualPrime)
    (hq : actualGood familyTwo familyTwo_special (family₂_sign_fixed _) q)
    (he : ∀ j, src₁ j % 2 = 0 → secondV q (secondOriginalRawLabels j) ≤ 1) :
    ∀ j, color j = 2 → secondV q (secondOriginalRawLabels j) < 1 := by
  intro j hj
  have h₁ : src₁ j%2 = 0 := by rw [src₁,hj]
  have h₂ : src₂ j%2 = 1 := by rw [src₂,hj]
  apply second_integral_odd_small q hq _ _ (he j h₁)
  simp only [secondOriginalRawLabels,scale,h₂,pow_one,map_mul,trueNormalized_sign,trueParam_sign,mul_neg]

/-- This reduction starts with a pole in the physical pencil and ends with a
point of the original four-column map in the very same adic residue. -/
theorem second_ordinary_pole_reduction (q : SecondActualPrime)
    (hq : actualGood familyTwo familyTwo_special (family₂_sign_fixed _) q)
    (he : ∀ j, src₁ j % 2 = 0 → secondV q (secondOriginalRawLabels j) ≤ 1)
    (hp : ¬actualUnscaledFinite src₂ familyTwo familyTwo_special q) :
    let y := secondFiniteResidueConstants q ∘ vars 31
    ∃ u : AffineB.Labels (SecondFiniteResidue q), (∃ j, src₁ j % 2 = 1 ∧ u j = 1) ∧
      (H u = scale dst₂ 1 (scale dst₁ 0 y) ∨
        (H u = scale dst₂ 0 (scale dst₁ 0 y) ∧ ∃ j, color j = 2 ∧ u j = 1)) := by
  have h₂ := second_raw_ordinary_small q hq he
  have ht : trueParam ≠ 0 := fun h =>
    X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (h.trans (map_zero _).symm))
  have hz : ∃ j, 1 < secondV q (secondOriginalRawLabels j) := by
    by_contra hn
    exact hp ((second_unscaled_iff q).mpr fun j => le_of_not_gt (fun h => hn ⟨j,h⟩))
  have hy : IsLocalRing.residue (SecondFiniteInteger q) ∘ secondFiniteTargetUnit q =
      secondFiniteResidueConstants q ∘ vars 31 := funext (secondFiniteTargetUnit_residue q)
  have hh := SecondPole.normalized_residue (secondV q) trueParam secondOriginalRawLabels
    (secondFiniteTargetUnit q) ht (secondAdic_trueParam_small q) he h₂ hz true_unscaledTwo
  dsimp only
  rw [←hy]
  exact hh

#print axioms second_raw_ordinary_small
#print axioms second_ordinary_pole_reduction

end
end MultiplicationBudget.BReflection.Semilinear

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


/-- The two independent pure columns both disappear from the target.
The eight surviving base labels are the actual residues, indexed by 4j. -/
def secondJointIncidence (q : SecondActualPrime) : Prop :=
  letI : Algebra ℚ (SecondFiniteResidue q) :=
    ((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let y := secondFiniteResidueConstants q ∘ vars 31
  ∃ u : AffineB.Labels (SecondFiniteResidue q),
    H u = scale dst₂ 0 (scale dst₁ 0 y) ∧ SecondPole.jointRows u ∧
    (u 23 ≠ 0 ∨ u 24 ≠ 0) ∧ (u 15 ≠ 0 ∨ u 16 ≠ 0) ∧ (u 23 ≠ 0 ∨ u 15 ≠ 0)

theorem second_ordinary_joint (q : SecondActualPrime)
    (hq : actualGood familyTwo familyTwo_special (family₂_sign_fixed _) q)
    (hb : ∀ j, src₁ j % 2 = 0 → secondV q (secondOriginalRawLabels j) ≤ 1) (hp : ¬actualUnscaledFinite src₂ familyTwo familyTwo_special q) :
    secondJointIncidence q := by
  let _ : Algebra ℚ (SecondFiniteResidue q) :=
    ((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let _ : CharZero (SecondFiniteResidue q) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (SecondFiniteResidue q)).injective
  have hy := secondFiniteResidueLabels_independent q
  obtain ⟨u,h₁,h | ⟨h,h₂⟩⟩ := second_ordinary_pole_reduction q hq hb hp
  · exact (SecondPole.retained_impossible u _ hy h h₁).elim
  have hj := SecondPole.lost_joint u _ hy h h₁ h₂
  exact ⟨u,h,hj,SecondPole.joint_leading u hj⟩

theorem second_ordinary_finite (q : SecondActualPrime)
    (hq : actualGood familyTwo familyTwo_special (family₂_sign_fixed _) q)
    (hb : ∀ j, src₁ j % 2 = 0 → secondV q (secondOriginalRawLabels j) ≤ 1) : actualUnscaledFinite src₂ familyTwo familyTwo_special q := by
  let _ : Algebra ℚ (SecondFiniteResidue q) :=
    ((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let _ : CharZero (SecondFiniteResidue q) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (SecondFiniteResidue q)).injective
  by_contra hp
  obtain ⟨u,_,hj,_⟩ := second_ordinary_joint q hq hb hp
  exact SecondPole.no_joint u hj

/-- No hidden poles in the ten first-odd raw source coordinates. -/
theorem second_ordinary_iff (q : SecondActualPrime) (hq : secondGood q) :
    actualUnscaledFinite src₂ familyTwo familyTwo_special q ↔
      ∀ j, src₁ j % 2 = 0 → secondV q (secondOriginalRawLabels j) ≤ 1 :=
  ⟨fun h j _ => (second_unscaled_iff q).mp h j,second_ordinary_finite q hq⟩

theorem second_pole_iff_ordinary (q : SecondActualPrime) (hq : secondGood q) :
    ¬actualUnscaledFinite src₂ familyTwo familyTwo_special q ↔
      ∃ j, src₁ j%2=0 ∧ 1 < secondV q (secondOriginalRawLabels j) := by
  rw [second_ordinary_iff q hq]
  constructor
  · intro h
    by_contra he
    exact h (fun j hj => le_of_not_gt (fun hl => he ⟨j,hj,hl⟩))
  rintro ⟨j,hj,h⟩ hk
  exact h.not_ge (hk j hj)

#print axioms second_ordinary_iff
#print axioms second_pole_iff_ordinary
#print axioms second_ordinary_finite
#print axioms secondJointIncidence
#print axioms second_ordinary_joint

end
end MultiplicationBudget.BReflection.Semilinear
