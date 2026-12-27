import SecondPoleLinkSourceGrade
import SecondPoleLinkGround
import SixthActualNumeratorSource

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

def secondGenerated (q : SecondActualPrime) (K : IntermediateField ℚ (secondK q)) :
    Subring PencilSource where
  carrier := {x | ∃ a, primeToField (secondIdeal q) a=x ∧ IsLocalRing.residue (secondDVR q) a ∈ K}
  zero_mem' := ⟨0,map_zero _,by rw [map_zero];exact K.zero_mem⟩
  one_mem' := ⟨1,map_one _,by rw [map_one];exact K.one_mem⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
    exact ⟨x+y,map_add _ _ _,by rw [map_add];exact K.add_mem hx hy⟩
  neg_mem' := by
    rintro _ ⟨x,rfl,hx⟩
    exact ⟨-x,map_neg _ _,by rw [map_neg];exact K.neg_mem hx⟩
  mul_mem' := by
    rintro _ _ ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
    exact ⟨x*y,map_mul _ _ _,by rw [map_mul];exact K.mul_mem hx hy⟩

variable (q : SecondActualPrime) (K : IntermediateField ℚ (secondK q))

theorem secondGenerated_iff (x : PencilSource) :
    x∈secondGenerated q K ↔ secondV q x≤1 ∧
      takeResidue (primeToField (secondIdeal q)) x ∈ K := by
  let i := primeToField (secondIdeal q)
  have hi := primeToField_injective (secondIdeal q)
  constructor
  · rintro ⟨a,rfl,h⟩
    rw [take_from i hi]
    exact ⟨(second_scalar_local_iff q _).mp ⟨a,rfl⟩,h⟩
  rintro ⟨hx,hk⟩
  have hf : ∀ x, (∃ a, i a=x) ↔ secondV q x≤1 := second_scalar_local_iff q
  obtain ⟨a,rfl⟩ := (hf _).mpr hx
  rw [take_from i hi] at hk
  exact ⟨a,rfl,hk⟩

theorem secondGenerated_small (x : PencilSource) (hx : secondV q x<1) :
    x∈secondGenerated q K := by
  rw [secondGenerated_iff,take_small (secondV q) (primeToField (secondIdeal q))
    (primeToField_injective (secondIdeal q)) (second_scalar_local_iff q) x hx]
  exact ⟨hx.le,K.zero_mem⟩

theorem secondGenerated_rat (r : ℚ) : algebraMap ℚ PencilSource r∈secondGenerated q K := by
  let φ := (ground (F:=L 31) (secondIdeal q)).comp (algebraMap ℚ (L 31))
  let _ := φ.toAlgebra
  refine ⟨algebraMap ℚ (secondDVR q) r,map_algebra_rat (primeToField (secondIdeal q)) r,?_⟩
  rw [map_algebra_rat]
  exact K.algebraMap_mem r

theorem secondGenerated_label (j : Fin 31) :
    secondTrueY j∈secondGenerated q K ↔ secondY q j∈K := by
  rw [secondGenerated_iff,second_residue_ground,secondAdic_trueLabels_unit]
  exact and_iff_right le_rfl

theorem secondGenerated_near (x y : PencilSource) (hx : x∈secondGenerated q K)
    (h : secondV q (y-x)<1) : y∈secondGenerated q K := by
  have hy := (secondGenerated q K).add_mem (secondGenerated_small q K _ h) hx
  rwa [sub_add_cancel] at hy

theorem secondGenerated_marked (x y : PencilSource) (hx : Marked (secondGenerated q K) trueParam x)
    (h : secondV q (y-x)<secondV q trueParam) :
    Marked (secondGenerated q K) trueParam y := by
  have hp : 0<secondV q trueParam := zero_le.trans_lt h
  apply secondGenerated_near q K _ _ hx
  rw [←sub_div,map_div₀]
  exact (div_lt_one₀ hp).mpr h

#print axioms secondGenerated
#print axioms secondGenerated_iff
#print axioms secondGenerated_small
#print axioms secondGenerated_rat
#print axioms secondGenerated_label
#print axioms secondGenerated_near
#print axioms secondGenerated_marked

end
end MultiplicationBudget.BReflection.Semilinear

