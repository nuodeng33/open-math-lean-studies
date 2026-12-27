import FirstPoleHiddenChart
import FirstPoleAxisHidden
import FirstPoleAxisFactor

/-! The complete finite high chart in the first pencil. The boundedness
of the six upper coefficients and the fourth slot excludes an escaping
odd place without imposing any bound on the constant or the low shifts. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsDedekindDomain Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000
open MF25.ReflectionSixthPacket.Chart


local instance : Algebra PencilField PencilSource := pencilAlgebra familyOne familyOne_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyOne familyOne_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyOne familyOne_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyOne familyOne_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource := .trans_faithfulSMul PencilBase PencilField PencilSource

open scoped Classical
local notation "C₁" => FirstOriginalIntegral
local instance : IsDedekindDomain C₁ := IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₁
local instance : IsFractionRing C₁ PencilSource := integralClosure.isFractionRing_of_finite_extension PencilField PencilSource



variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K}

theorem finite_high_closed (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (hs : freeScale A.valuation x<1) : ∀ i, A.valuation (x.val i)≤1 := by
  let : CharZero (IsLocalRing.ResidueField A) := residual_charZero hc
  by_contra ex
  obtain ⟨pole,big⟩ := constant_escape hc x ht h4 ex hs
  obtain ⟨c,hd,hz,hi⟩ := zero_representative hc x ht h4 pole
  obtain ⟨ω,z,a,ind,dir⟩ := Tangent.acquire hc x ht h4 hd hz hi hs big
  exact a.exclusion ind dir

theorem odd_outside_finite_high [IsAlgClosed K] (hc : CenteredAtZero A.valuation)
    (i : Fintype FirstPlaces) {q : FirstPlaces} (hq : q ∈ firstOddPoles i) :
    ∃ σ : FirstEmb K, supports A.valuation q σ ∧
      let x := original K σ
      escapes A.valuation x ∧ ¬packet A.valuation x ∧ Alternatives A.valuation x.val ∧
      (Six.bounded A.valuation (highCoeffs x.val) →
        1<A.valuation ((AffineB.twelfth x.val).coeff 4)) := by
  obtain ⟨σ,supp,ex,no,alt,rule⟩ := odd_constant_required hc i hq
  refine ⟨σ,supp,ex,no,alt,?_⟩
  intro ht
  exact lt_of_not_ge (fun h4 => ex (finite_high_closed hc _ ht h4 (rule ht h4).1))

#print axioms finite_high_closed
#print axioms odd_outside_finite_high
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
