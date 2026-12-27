import FirstPolePSigned
import FirstPoleLowResult

/-! A common positive odd scale which also bounds the independent
linear displacement. At a retained place it is strictly below one. -/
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



variable {K Γ : Type} [Field K] [CharZero K] [Algebra PencilField K]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}

def freeScale (v : Valuation K Γ) (x : AffineB.Fiber (target K dst₁)) :=
  max (oddScale v x) (v (origInput x.val).r)

variable {A : ValuationSubring K}

theorem freeScale_lt (hc : CenteredAtZero A.valuation)
    {q : FirstPlaces} {σ : FirstEmb K} (hs : supports A.valuation q σ) (hq : retainedAway q)
    (ht : Six.bounded A.valuation (highCoeffs (original K σ).val))
    (h4 : A.valuation ((AffineB.twelfth (original K σ).val).coeff 4)≤1) :
    freeScale A.valuation (original K σ)<1 := by
  let x := original K σ
  have row : sendRaw (firstMap σ) sourceRows=originalRows x.val :=
    (rows_image σ).trans (actual_extract x).symm
  obtain ⟨_,_,_,_,_,_,_,_,_,r,_⟩ := source_signed
  have b := (low_displacement_integral hc x ht h4).2
  exact max_lt (oddScale_lt hc hs hq ht) (small_source hs hq r (congrArg Raw.r row) b)

theorem free_representative (v : Valuation K Γ) (x : AffineB.Fiber (target K dst₁)) :
    ∃ ω : K, ω≠0 ∧ v ω=freeScale v x ∧
      (ω=parameter K ∨ v (parameter K)<v ω) := by
  obtain ⟨u,h,hv,he⟩ := representative v x
  unfold freeScale
  rw [←hv]
  rcases le_or_gt (v (origInput x.val).r) (v u) with hr|hr
  · exact ⟨u,h,(max_eq_left hr).symm,he⟩
  have pos : 0 < v (origInput x.val).r :=
    (pos_of_ne_zero (v.ne_zero_iff.mpr h)).trans hr
  have low : v (parameter K) ≤ v u := by
    rcases he with e|e
    · exact le_of_eq (congrArg v e.symm)
    exact e.le
  exact ⟨_,v.ne_zero_iff.mp pos.ne',(max_eq_right hr.le).symm,Or.inr (low.trans_lt hr)⟩

#print axioms freeScale_lt
#print axioms free_representative
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
