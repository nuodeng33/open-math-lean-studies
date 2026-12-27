import FirstPoleHighLabels
import FirstPoleLimit
import FirstPoleSpin
import FirstPoleBoundLow
import FirstPoleOdd

/-! A pole with bounded fourth and higher part in the first pencil
forces a divergence in the constant displacement or the emergence
of an odd scale strictly larger than the target parameter. -/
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

theorem bounded_visible (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (hc0 : A.valuation (origInput x.val).c≤1)
    (hd : freeScale A.valuation x≤A.valuation (parameter K)) :
    ∀ i, A.valuation (x.val i)≤1 := by
  obtain ⟨d,r⟩ := max_le_iff.mp hd
  have hx := le_of_not_gt (fun h => high_visible_impossible hc x ht h4 h hc0 d r)
  have hu := le_of_not_gt (fun h => vertical_impossible hc x ht h4 hx h hc0 d r)
  obtain ⟨s,l⟩ := low_displacement_integral hc x ht h4
  exact regular_source hc x ht h4 hx hu hc0 s l

theorem finite_chart (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (escape : escapes A.valuation x) :
    1 < A.valuation (origInput x.val).c ∨
      A.valuation (parameter K) < freeScale A.valuation x := by
  by_contra! bad
  exact escape (bounded_visible hc x ht h4 bad.1 bad.2)

theorem odd_chart_refined [IsAlgClosed K] (hc : CenteredAtZero A.valuation)
    (i : Fintype FirstPlaces) {q : FirstPlaces} (hq : q ∈ firstOddPoles i) :
    ∃ σ : FirstEmb K, supports A.valuation q σ ∧
      let x := original K σ
      escapes A.valuation x ∧ ¬packet A.valuation x ∧ Alternatives A.valuation x.val ∧
      (Six.bounded A.valuation (highCoeffs x.val) →
      A.valuation ((AffineB.twelfth x.val).coeff 4)≤1 →
        freeScale A.valuation x < 1 ∧
        (1 < A.valuation (origInput x.val).c ∨
          A.valuation (parameter K) < freeScale A.valuation x)) := by
  obtain ⟨ret,_,_,σ,supp,ex,no,alt⟩ := odd_place_chart hc i hq
  refine ⟨σ,supp,ex,no,alt,?_⟩
  intro ht h4
  exact ⟨freeScale_lt hc supp ret ht h4,finite_chart hc _ ht h4 ex⟩

#print axioms bounded_visible
#print axioms finite_chart
#print axioms odd_chart_refined
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
