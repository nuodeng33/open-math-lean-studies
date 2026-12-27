import SecondPoleLinkShiftUnits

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
local instance (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


/-- The graph of reduction at the original place, including the
integrality assertion needed by every subsequent ring operation. -/
structure DispRed (q : SecondActualPrime) (x : PencilSource) (y : secondK q) : Prop where
  bound : secondV q x≤1
  val : takeResidue (primeToField (secondIdeal q)) x=y

namespace DispRed

variable {q : SecondActualPrime} {x z : PencilSource} {y t : secondK q}

theorem small (hx : secondV q x<1) : DispRed q x 0 :=
  ⟨hx.le,take_small (secondV q) _ (primeToField_injective (secondIdeal q))
    (second_scalar_local_iff q) x hx⟩

theorem here (hx : secondV q x≤1) :
    DispRed q x (takeResidue (primeToField (secondIdeal q)) x) := ⟨hx,rfl⟩

theorem num (q : SecondActualPrime) (n : ℕ) : DispRed q (n:PencilSource) (n:secondK q) := by
  refine ⟨?_,take_natural _ (primeToField_injective (secondIdeal q)) n⟩
  by_cases h : n=0
  · rw [h,Nat.cast_zero,map_zero];exact zero_le
  exact (secondAdic_nat_unit q n h).le

theorem add (h : DispRed q x y) (k : DispRed q z t) : DispRed q (x+z) (y+t) :=
  ⟨(secondV q).map_add_le h.bound k.bound,
    (take_add (secondV q) _ (primeToField_injective (secondIdeal q)) (second_scalar_local_iff q)
      x z h.bound k.bound).trans (congrArg₂ (· + ·) h.val k.val)⟩

theorem sub (h : DispRed q x y) (k : DispRed q z t) : DispRed q (x-z) (y-t) :=
  ⟨(secondV q).map_sub_le h.bound k.bound,
    (take_difference (secondV q) _ (primeToField_injective (secondIdeal q)) (second_scalar_local_iff q)
      h.bound k.bound).trans (congrArg₂ (· - ·) h.val k.val)⟩

theorem mul (h : DispRed q x y) (k : DispRed q z t) : DispRed q (x*z) (y*t) :=
  ⟨by rw [map_mul]; exact (mul_le_of_le_one_left zero_le h.bound).trans k.bound,
    (take_mul (secondV q) _ (primeToField_injective (secondIdeal q)) (second_scalar_local_iff q)
      x z h.bound k.bound).trans (congrArg₂ (· * ·) h.val k.val)⟩

theorem pow (h : DispRed q x y) (n : ℕ) : DispRed q (x^n) (y^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];simpa only [Nat.cast_one] using num q 1
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h

theorem div (h : DispRed q x y) (k : DispRed q z t) (ht : t≠0) :
    DispRed q (x/z) (y/t) := by
  have ht' : takeResidue (primeToField (secondIdeal q)) z≠0 := k.val.symm ▸ ht
  have h1 := take_nonzero_norm (secondV q) _ (primeToField_injective (secondIdeal q))
    (second_scalar_local_iff q) k.bound ht'
  refine ⟨by rw [map_div₀,h1,div_one];exact h.bound,?_⟩
  rw [take_divisor (secondV q) _ (primeToField_injective (secondIdeal q))
    (second_scalar_local_iff q) h.bound h1 ht',h.val,k.val]

theorem via (h : DispRed q x y) (hx : z=x) (hy : y=t) : DispRed q z t := by
  rw [hx,←hy]
  exact h

theorem eq (h : DispRed q x y) (k : DispRed q z t) (e : x=z) : y=t :=
  h.val.symm.trans ((congrArg (takeResidue (primeToField (secondIdeal q))) e).trans k.val)

theorem vanish (h : DispRed q x y) (e : x=0) : y=0 := by
  rw [←h.val,e,take_zero _ (primeToField_injective (secondIdeal q))]

end DispRed

#print axioms DispRed
#print axioms DispRed.small
#print axioms DispRed.here
#print axioms DispRed.num
#print axioms DispRed.add
#print axioms DispRed.sub
#print axioms DispRed.mul
#print axioms DispRed.pow
#print axioms DispRed.div
#print axioms DispRed.via
#print axioms DispRed.eq
#print axioms DispRed.vanish

end
end MultiplicationBudget.BReflection.Semilinear

