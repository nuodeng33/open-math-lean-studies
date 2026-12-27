import SecondPoleLinkPeakEightSystem
import SecondPoleLinkPeakEightAlpha
import SecondPoleLinkPeakExtraOcticSpeed
import SecondPoleLinkPeakExtraAlphaEnd

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightAlphaEnd1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightAlphaEnd2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightAlphaEnd3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightAlphaEnd4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightAlphaEnd5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightAlphaEnd6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightAlphaEnd7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightAlphaEnd8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightAlphaEnd9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open IsLocalRing MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Tail


open MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual

/-- In the octic chart, integral normalized t and c force integral x
at the actual good primes of odd residue degree. No condition on u or on
the size of the odd coefficients is imposed. -/
theorem second_eight_bounded_x (q : SecondActualPrime) (hq : secondGood q)
    (ho : Odd (secondInertia q)) (h : secondEightPeak q)
    (short : secondV q secondOriginalEvenRow.t≤secondV q secondOriginalEvenRow.d^2 →
      secondV q secondOriginalEvenRow.s^2<secondV q secondOriginalEvenRow.d^5)
    (ht : secondV q secondOriginalEvenRow.t≤secondV q secondOriginalEvenRow.d^2)
    (hc : secondV q secondOriginalEvenRow.c≤secondV q secondOriginalEvenRow.d^3) :
    secondV q secondOriginalEvenRow.x≤secondV q secondOriginalEvenRow.d := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let μ := z.d⁻¹
  let i := primeToField (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  have dp : 0<v z.d := zero_lt_one.trans h.1
  have d0 := v.pos_iff.mp dp
  have bv : v (μ^2*z.t)≤1 := by
    unfold μ
    rw [map_mul,map_pow,map_inv₀,inv_pow,inv_mul_le_iff₀ (pow_pos dp _),mul_one]
    exact ht
  have bc : v (μ^3*z.c)≤1 := by
    unfold μ
    rw [map_mul,map_pow,map_inv₀,inv_pow,inv_mul_le_iff₀ (pow_pos dp _),mul_one]
    exact hc
  obtain ⟨t,et⟩ := (hv _).mpr bv
  obtain ⟨c,ec⟩ := (hv _).mpr bc
  have k := OcticScale.finite h (short ht)
  obtain ⟨d,frame⟩ := k.select hq
  have ed : i 1=μ*z.d := by rw [map_one,inv_mul_cancel₀ d0]
  let w := Sector.Point.map (residue (secondDVR q)) (d.point t c 1)
  have system : Sector.System w := frame.system t c 1 et ec ed
  have unit : w.d=1 := map_one _
  have irr : (3*w.t+3)^2≠30 := second_peak_no30 q ho _
  by_contra! high
  have hx : 1<v (μ*z.x) := by
    unfold μ
    rw [map_mul,map_inv₀,one_lt_inv_mul₀ dp]
    exact high
  rcases frame.alpha_chart ho hx with ⟨p,l,ax,top,e⟩|⟨p,ax,top,e⟩
  · exact Alpha.impossible ax top (system.direct unit p l top.1 e) irr
  exact Alpha.impossible ax top (system.swapped unit p top.1 e) irr


#print axioms second_eight_bounded_x


/-- Necessary growth conditions on the original source field. All
valuation comparisons here refer to the actual physical prime. -/
def secondEightBand (q : SecondActualPrime) : Prop :=
  let v := secondV q
  let w := secondOriginalEvenRow
  secondEightPeak q ∧
    (v w.t≤v w.d^2 → v w.s^2<v w.d^5) ∧
    (v w.d^2<v w.t → v w.s^2<v w.d*v w.t^2 ∧ v w.c^2*v w.s^2<v w.d^3*v w.t^4)

#print axioms secondEightBand

end
end MultiplicationBudget.BReflection.Semilinear
