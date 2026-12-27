import FirstPoleCompositeSum
import FirstPoleVisible

/-! At the scale of the target the entire ordered source is finite,
even when the constant and the original octic are allowed to escape
at the outset. An odd pole in the finite high chart must therefore
give a strictly larger odd scale. -/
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

theorem visible_closed (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (hd : freeScale A.valuation x≤A.valuation (parameter K)) :
    ∀ i, A.valuation (x.val i)≤1 := by
  refine bounded_visible hc x ht h4 ?_ hd
  by_contra! hp
  obtain ⟨d,hz,zero,high⟩ := zero_representative hc x ht h4 hp
  obtain ⟨a,b⟩ := visible_ratio_bounds hc x ht h4 hp hd hz zero high
  exact quartic_dominant_impossible hc x ht h4 hp hd hz zero a b

theorem odd_chart_strict [IsAlgClosed K] (hc : CenteredAtZero A.valuation)
    (i : Fintype FirstPlaces) {q : FirstPlaces} (hq : q ∈ firstOddPoles i) :
    ∃ σ : FirstEmb K, supports A.valuation q σ ∧
      let x := original K σ
      escapes A.valuation x ∧ ¬packet A.valuation x ∧ Alternatives A.valuation x.val ∧
      (Six.bounded A.valuation (highCoeffs x.val) →
      A.valuation ((AffineB.twelfth x.val).coeff 4)≤1 →
        freeScale A.valuation x < 1 ∧
        A.valuation (parameter K) < freeScale A.valuation x) := by
  obtain ⟨ret,_,_,σ,supp,ex,no,alt⟩ := odd_place_chart hc i hq
  refine ⟨σ,supp,ex,no,alt,?_⟩
  intro ht h4
  exact ⟨freeScale_lt hc supp ret ht h4,lt_of_not_ge (fun h => ex (visible_closed hc _ ht h4 h))⟩

#print axioms visible_closed
#print axioms odd_chart_strict
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
