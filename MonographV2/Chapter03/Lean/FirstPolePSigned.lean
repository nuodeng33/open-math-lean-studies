import FirstPoleWindow
import FirstPoleFree
import FirstPoleTest

/-! At a fixed place with trivial action on the residue field the
four possible odd scales all tend to zero. No choice of a new
uniformizer in the original field is required. -/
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

omit [CharZero K] in
theorem small_source {q : FirstPlaces} {σ : FirstEmb K} (hs : supports v q σ)
    (hq : retainedAway q) {a : PencilSource} {z : K}
    (odd : fractionSign P31 a= -a) (ident : firstMap σ a=z)
    (hz : v z≤1) : v z<1 := by
  change σ a=z at ident
  rw [←ident] at hz ⊢
  exact (hs.small a).mpr (first_integral_odd_small q hq.1 a odd
    ((original_regular q a).mpr ((hs a).mp hz)))

theorem oddScale_lt (hc : CenteredAtZero v)
    {q : FirstPlaces} {σ : FirstEmb K} (hs : supports v q σ) (hq : retainedAway q)
    (ht : Six.bounded v (highCoeffs (original K σ).val)) :
    oddScale v (original K σ)<1 := by
  let x := original K σ
  have row : sendRaw (firstMap σ) sourceRows=originalRows x.val :=
    (rows_image σ).trans (actual_extract x).symm
  obtain ⟨_,b,_,_,g,_,_,_,_,_,p⟩ := source_signed
  have sc := (scaled_divisions hc x ht).1
  unfold oddScale at sc
  dsimp only at sc
  rw [max_le_iff,max_le_iff,max_le_iff] at sc
  exact max_lt (max_lt hc.small
    (small_source hs hq b (congrArg Raw.b row) sc.1.2))
    (max_lt (small_source hs hq g (congrArg Raw.G row) sc.2.1)
      (small_source hs hq p (congrArg Raw.P row) sc.2.2))

theorem representative (v : Valuation K Γ) (x : AffineB.Fiber (target K dst₁)) :
    ∃ ω : K, ω≠0 ∧ v ω=oddScale v x ∧
      (ω=parameter K ∨ v (parameter K)<v ω) := by
  let w := origInput x.val
  let P := pOf (AffineB.F x.val) (sectionT (AffineB.F x.val) w)
  have h : v (parameter K)≤oddScale v x := (le_max_left _ _).trans (le_max_left _ _)
  rcases h.eq_or_lt with h|h
  · exact ⟨_,parameter_ne K,h,Or.inl rfl⟩
  have exists_max (a b : K) : ∃ c : K, v c=max (v a) (v b) := by
    rcases le_total (v a) (v b) with l|l
    · exact ⟨b,(max_eq_right l).symm⟩
    exact ⟨a,(max_eq_left l).symm⟩
  obtain ⟨a,ha⟩ := exists_max (parameter K) w.b
  obtain ⟨b,hb⟩ := exists_max w.g (P.coeff 11)
  obtain ⟨c,hc⟩ := exists_max a b
  have he : v c=oddScale v x := hc.trans (congrArg₂ max ha hb)
  exact ⟨c,v.ne_zero_iff.mp (ne_of_gt ((oddScale_pos v x).trans_eq he.symm)),he,
    Or.inr (h.trans_eq he.symm)⟩

#print axioms small_source
#print axioms oddScale_lt
#print axioms representative
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
