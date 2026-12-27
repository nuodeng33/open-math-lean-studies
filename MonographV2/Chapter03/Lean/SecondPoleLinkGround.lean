import SecondPoleLinkPrime
import SecondPoleLinkRows
import SecondPoleLinkMiddleRange

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

variable {K Γ R : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  [CommRing R] [IsLocalRing R]
  (v : Valuation K Γ) (i : R →+* K) (hi : Function.Injective i)
  (hv : ∀ x, (∃ a, i a=x) ↔ v x≤1)
local notation "ρ" => IsLocalRing.residue R

def takeResidue (x : K) : IsLocalRing.ResidueField R := by
  classical
  exact if h : ∃ a, i a=x then ρ h.choose else 0

include hi in
theorem take_from (a : R) : takeResidue i (i a)=ρ a := by
  classical
  have h : ∃ b, i b=i a := ⟨a,rfl⟩
  unfold takeResidue
  rw [dite_eq_left h,hi h.choose_spec]

include hi in
theorem take_zero : takeResidue i 0=0 := by rw [←map_zero i,take_from i hi,map_zero]

include hi in
theorem take_one : takeResidue i 1=1 := by rw [←map_one i,take_from i hi,map_one]

include hi hv in
theorem take_small (x : K) (hx : v x<1) : takeResidue i x=0 := by
  obtain ⟨a,rfl⟩ := (hv x).mpr hx.le
  rw [take_from i hi]
  exact strict_zero v i hi hv a hx

include hi hv in
theorem take_add (x y : K) (hx : v x≤1) (hy : v y≤1) :
    takeResidue i (x+y)=takeResidue i x+takeResidue i y := by
  obtain ⟨a,rfl⟩ := (hv x).mpr hx
  obtain ⟨b,rfl⟩ := (hv y).mpr hy
  rw [←map_add,take_from i hi,take_from i hi,take_from i hi,map_add]

include hi hv in
theorem take_mul (x y : K) (hx : v x≤1) (hy : v y≤1) :
    takeResidue i (x*y)=takeResidue i x*takeResidue i y := by
  obtain ⟨a,rfl⟩ := (hv x).mpr hx
  obtain ⟨b,rfl⟩ := (hv y).mpr hy
  rw [←map_mul,take_from i hi,take_from i hi,take_from i hi,map_mul]

#print axioms takeResidue
#print axioms take_from
#print axioms take_small
#print axioms take_add
#print axioms take_mul
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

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

open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource

theorem second_residue_ground (q : SecondActualPrime) (j : Fin 31) :
    takeResidue (primeToField (secondIdeal q)) (secondTrueY j)=secondY q j := by
  let i := primeToField (secondIdeal q)
  let a := algebraMap PencilBase (secondDVR q) (C (vars 31 j))
  have hh : i a=secondTrueY j := by
    change primeToField (secondIdeal q)
      (algebraMap PencilBase (Localization.AtPrime (secondIdeal q)) (C (vars 31 j)))=_
    rw [primeToField_base]
    rfl
  rw [←hh,take_from i (primeToField_injective (secondIdeal q))]
  rfl

theorem second_dual_ground (j : Fin 31) :
    secondOriginalDualTarget.coeff j.val=secondDualTargetLabels secondOriginalTargetLabels j := by
  simp only [secondOriginalDualTarget,NormalB.target,coeff_add,coeff_X_pow,
    NormalB.series_get,show ¬j.val=32 by omega,ite_false,zero_add]

#print axioms second_residue_ground
#print axioms second_dual_ground
end
end MultiplicationBudget.BReflection.Semilinear
