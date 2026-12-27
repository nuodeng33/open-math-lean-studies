import SecondPoleLinkColumnValues
import SecondPoleLinkReduction

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 1800000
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
local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource

theorem second_residue_center (q : SecondActualPrime) (x y : PencilSource)
    (hx : secondV q x≤1) (hy : secondV q y≤1) (hs : secondV q (x-3*y/8)<1) :
    let r := takeResidue (primeToField (secondIdeal q))
    8*r x-3*r y=0 := by
  let i := primeToField (secondIdeal q)
  let V := secondV q
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ V x≤1 := second_scalar_local_iff q
  obtain ⟨a,rfl⟩ := (hv x).mpr hx
  obtain ⟨b,rfl⟩ := (hv y).mpr hy
  have hu : V (i (8*a-3*b))<1 := by
    rw [map_sub,map_mul,map_ofNat,map_mul,map_ofNat,show 8*i a-3*i b=8*(i a-3*i b/8) by ring,
      map_mul,show V 8=1 from secondAdic_nat_unit q 8 (by decide),one_mul]
    exact hs
  have hh := strict_zero V i hi hv _ hu
  rw [map_sub,map_mul,map_ofNat,map_mul,map_ofNat] at hh
  dsimp only
  rw [take_from i hi,take_from i hi]
  exact hh

theorem second_column_polynomial (q : SecondActualPrime) (A B : PencilSource)
    (hA0 : A≠0) (hB0 : B≠0)
    (hA : secondV q A≤1) (hParam : secondV q trueParam≤secondV q A)
    (hB : 1≤secondV q B)
    (ha : secondV q secondOriginalEvenRow.a≤secondV q A)
    (hb : secondV q secondOriginalOddRow.b≤secondV q B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤secondV q A)
    (hg : secondV q secondOriginalOddRow.g≤secondV q B)
    (p : Column (DualNumber PencilSource) (secondK q)
      (secondFiniteValGrade (secondV q) (secondV q A) (secondV q B) hA))
    (swap : Bool)
    (h₂₈ : p.b secondOriginalDualTarget 7=secondY q 28)
    (h₂₄ : p.b secondOriginalDualTarget 6=secondY q 24)
    (h₂₀ : p.b secondOriginalDualTarget 5=secondY q 20)
    (h₇ : p.d secondOriginalDualTarget 7=secondY q (topSlot swap))
    (h₆ : p.d secondOriginalDualTarget 6=secondY q (midSlot swap))
    (h₅ : p.d secondOriginalDualTarget 5=secondY q (nextSlot swap))
    (h₄ : p.d secondOriginalDualTarget 4=secondY q (lowSlot swap))
    (ht : 8*p.d (sectionT secondOriginalDualTarget secondOriginalDualRow) 2-
      3*p.d secondOriginalDualTarget 7=0)
    (hl : p.d (lOf secondOriginalDualTarget (sectionT secondOriginalDualTarget secondOriginalDualRow)) 1=0)
    (hp : p.d (pOf secondOriginalDualTarget (sectionT secondOriginalDualTarget secondOriginalDualRow)) 2=0)
    (h0 : p.d secondPureIntercept 1=0) : Even (secondInertia q) := by
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have hT : SectionOK Y w T := sectionT_ok hy _
  obtain ⟨hgT,hO,hV,hP,hW,hL⟩ := second_undisplaced_grade q A B hA0 hB0 hA hParam hB ha hb hd hf hg
  have h := p.projected_polynomial hy hT.cent hgT hO hV hP hW hL hT.z0 hT.z4 hl hp h0 ht
  dsimp only at h
  rw [h₂₈,h₂₄,h₂₀,h₇,h₆,h₅,h₄] at h
  refine second_pure_root_even q swap (p.b T 2) ?_
  simp only [Terminal.V,Terminal.v,Terminal.w,Terminal.Q]
  exact h

#print axioms second_residue_center
#print axioms second_column_polynomial

end
end MultiplicationBudget.BReflection.Semilinear

