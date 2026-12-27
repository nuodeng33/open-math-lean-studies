import FirstPoleWideUpper
import FirstPoleWideCorrection
import FirstPoleWideEdge
import FirstPoleFiniteHighDone

/-! Two remaining directions in the quartic range. Both are necessary conditions on the original fiber. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4300000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}

def Remaining (A : ValuationSubring K) (x : AffineB.Fiber (target K dst₁)) (ω : K) : Prop :=
    let a := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y a
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let v := view A ω V
    let w := view A ω W
    let l := view A ω L
    let p := view A ω P
    let z := a.t⁻¹
    let y := red A (z*a.r/ω)
    Window A ω T V W L P (Y%ₘT) a.t a.c a.s a.r z ∧
    A.valuation (z^2*a.c)<1 ∧ 8*red A a.a=3*red A (constants K 30) ∧
    firstK v w=0 ∧ red A (z*a.s)=0 ∧ directionH v w=0 ∧ directionL v w=3*y ∧
    3*v 5+2*w 1=0 ∧ directionJ w l=0 ∧ p 11=0 ∧
    ((w 1≠0 ∧ y≠0 ∧ 1<A.valuation a.x ∧ l 6=0 ∧ A.valuation (z*a.c)≤1 ∧
      A.valuation a.s≤1 ∧ l 5=2*red A (z*a.c)*y ∧ 2*red A a.s*y= -directionN v p) ∨
      (w 1=0 ∧ v 5=0 ∧ y=0 ∧ l 5≠0))

theorem remaining_directions (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (pole : 1<A.valuation (origInput x.val).t) (small : oddScale A.valuation x<1)
    {ω : K} (scale : A.valuation ω=oddScale A.valuation x) : Remaining A x ω := by
  let : CharZero (ResidueField A) := residual_charZero hc
  have large := (precedes_target hc x ht pole).trans_eq scale.symm
  have hn : ω≠0 := A.valuation.ne_zero_iff.mp (scale.trans_ne (oddScale_pos A.valuation x).ne')
  have h := actual_window hc x ht pole hn scale (scale.trans_lt small)
  have m := below_square hc x ht pole small
  have lab := ((upper_labels hc x ht hn scale).2 large).2
  obtain ⟨k,ex,d,b,branch⟩ := h.two_directions m lab (not_flat hc x ht hn scale large)
  refine ⟨h,m,tenth_slot x h k,k,ex,d,b,lab,?_⟩
  rcases branch with ⟨nw,ny⟩|⟨ew,ev,ey,g⟩
  · obtain ⟨big,f,j,p,c,s,r,q⟩ := vertical_actual hc x ht scale large h m k d ex ny
    exact ⟨j,p,Or.inl ⟨nw,ny,big,f,c,s,r,q⟩⟩
  obtain ⟨j,p⟩ := horizontal_actual hc x large h m k ex ey ev ew
  exact ⟨j,p,Or.inr ⟨ew,ev,ey,g⟩⟩

#print axioms remaining_directions

open IsDedekindDomain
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



theorem retained_quartic [IsAlgClosed K] (hc : CenteredAtZero A.valuation)
    (i : Fintype FirstPlaces) {q : FirstPlaces} (hq : q ∈ firstOddPoles i) :
    ∃ σ : FirstEmb K, supports A.valuation q σ ∧
      let x := original K σ
      escapes A.valuation x ∧ ¬packet A.valuation x ∧ Alternatives A.valuation x.val ∧
      (Six.bounded A.valuation (highCoeffs x.val) →
        1<A.valuation ((AffineB.twelfth x.val).coeff 4) ∧
        A.valuation (parameter K)<oddScale A.valuation x ∧
        oddScale A.valuation x<1 ∧
        ∀ ω, A.valuation ω=oddScale A.valuation x → Remaining A x ω) := by
  obtain ⟨σ,supp,ex,no,alt,rule⟩ := odd_outside_finite_high hc i hq
  refine ⟨σ,supp,ex,no,alt,?_⟩
  intro ht
  have sm := oddScale_lt hc supp ((mem_firstOddPoles i q).mp hq).1 ht
  exact ⟨rule ht,precedes_target hc _ ht (rule ht),sm,
    fun _ e => remaining_directions hc _ ht (rule ht) sm e⟩

#print axioms retained_quartic
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
