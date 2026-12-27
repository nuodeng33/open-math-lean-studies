import FirstPoleOddDensity
import FirstPoleVisibleClosed

/-! In the finite high chart an escaping odd place now requires
both a pole in the constant and a larger odd scale. -/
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

theorem constant_escape (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (ex : escapes A.valuation x) (hs : freeScale A.valuation x<1) :
    1<A.valuation (origInput x.val).c ∧ A.valuation (parameter K)<freeScale A.valuation x := by
  have lt : A.valuation (parameter K)<freeScale A.valuation x :=
    lt_of_not_ge (fun h => ex (visible_closed hc x ht h4 h))
  obtain ⟨ω,hn,e,_⟩ := free_representative A.valuation x
  exact ⟨lt_of_not_ge (fun hc0 => ordinary_hidden_impossible hc x ht h4 hc0 ex hn e
    (e.trans_lt hs) (lt.trans_eq e.symm)),lt⟩

theorem odd_constant_required [IsAlgClosed K] (hc : CenteredAtZero A.valuation)
    (i : Fintype FirstPlaces) {q : FirstPlaces} (hq : q ∈ firstOddPoles i) :
    ∃ σ : FirstEmb K, supports A.valuation q σ ∧
      let x := original K σ
      escapes A.valuation x ∧ ¬packet A.valuation x ∧ Alternatives A.valuation x.val ∧
      (Six.bounded A.valuation (highCoeffs x.val) →
      A.valuation ((AffineB.twelfth x.val).coeff 4)≤1 →
        freeScale A.valuation x < 1 ∧
        1<A.valuation (origInput x.val).c ∧
        A.valuation (parameter K) < freeScale A.valuation x) := by
  obtain ⟨ret,_,_,σ,supp,ex,no,alt⟩ := odd_place_chart hc i hq
  refine ⟨σ,supp,ex,no,alt,?_⟩
  intro ht h4
  have s := freeScale_lt hc supp ret ht h4
  exact ⟨s,constant_escape hc _ ht h4 ex s⟩

#print axioms constant_escape
#print axioms odd_constant_required
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
