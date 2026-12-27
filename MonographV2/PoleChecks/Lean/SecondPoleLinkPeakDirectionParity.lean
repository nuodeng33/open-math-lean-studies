import SecondPoleLinkPeakDirectionNoLeading
import SecondPoleLinkPeakTurnTo31

/- The actual family-two pole mass defined by OrderedMassFormula.
Both archival interfaces are explicit and are discharged in the assembly
which imports the separately replayed finite-field certificates. -/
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


open SecondPole.Directional

theorem I₂_even_of_direction_certificates (B : Pending.Boundary)
    (done : Chart31.AxisExcluded) (ι : Fintype SecondActualPrime) : Even (I₂ ι) :=
  Nat.not_odd_iff_even.mp fun h=>Chart31.no_leading B done (I₂_odd_leading ι h)

#print axioms I₂_even_of_direction_certificates

end
end MultiplicationBudget.BReflection.Semilinear
