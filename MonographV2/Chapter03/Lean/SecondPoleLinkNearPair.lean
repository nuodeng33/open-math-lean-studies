import SecondPoleLinkNear
import SecondPoleLinkPairInputs
import SecondPoleLinkFourSix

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

open SecondPole

private theorem choose_larger (q : SecondActualPrime) (a b : PencilSource) :
    ∃ c, secondV q c=max (secondV q a) (secondV q b) := by
  rcases le_total (secondV q a) (secondV q b) with h|h
  · exact ⟨b,(max_eq_right h).symm⟩
  exact ⟨a,(max_eq_left h).symm⟩

theorem second_near_pair (q : SecondActualPrime) (A B : PencilSource)
    (hm : 0<secondV q A) (hA : secondV q A≤1) (hParam : secondV q trueParam≤secondV q A)
    (hB : 1≤secondV q B)
    (ha : secondV q secondOriginalEvenRow.a≤secondV q A)
    (hb : secondV q secondOriginalOddRow.b≤secondV q B)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤secondV q A)
    (hg : secondV q secondOriginalOddRow.g≤secondV q B)
    (hα : secondV q actualSecondShiftedA≤secondV q A)
    (hβ : secondV q secondFiniteShiftedB≤secondV q B)
    (ht : 1<secondV q secondOriginalEvenRow.t)
    (hc : secondV q secondOriginalEvenRow.c≤secondV q secondOriginalEvenRow.t)
    (hs : secondV q secondOriginalEvenRow.s≤secondV q secondOriginalEvenRow.t) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    v (z.s/z.t)≤v A ∧ v (u.r/z.t)≤v B ∧
      v (8*actualSecondShiftedA+3*(z.s/z.t))<v A ∧ v (8*secondFiniteShiftedB+3*(u.r/z.t))<v B := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  obtain ⟨M,hM⟩ := choose_larger q A (z.s/z.t)
  obtain ⟨N,hN⟩ := choose_larger q B (u.r/z.t)
  have h₁ : v A≤v M := (le_max_left _ _).trans hM.ge
  have h₂ : v B≤v N := (le_max_left _ _).trans hN.ge
  have h₃ : v (z.s/z.t)≤v M := (le_max_right _ _).trans hM.ge
  have h₄ : v (u.r/z.t)≤v N := (le_max_right _ _).trans hN.ge
  have hp := zero_lt_one.trans ht
  have ht0 : z.t≠0 := (_root_.map_ne_zero v).mp hp.ne'
  have hM' : v M≤1 := hM.trans_le (max_le hA (by rw [map_div₀];exact (div_le_one₀ hp).mpr hs))
  have ha' := hm.trans_le h₁
  have hb' := (zero_lt_one.trans_le hB).trans_le h₂
  have hcoef := second_pair_general q M N ((_root_.map_ne_zero v).mp ha'.ne')
    ((_root_.map_ne_zero v).mp hb'.ne') hM' (hParam.trans h₁) (hB.trans h₂)
    (ha.trans h₁) (hb.trans h₂) hd (hf.trans h₁) (hg.trans h₂) ht
    1 (1/z.t) (z.c/z.t) (map_one v).le (by rw [map_div₀];exact (div_le_one₀ hp).mpr hc)
    (one_mul _) (by field_simp;unfold z;ring) (by rw [one_div,inv_mul_eq_div];exact h₃)
    (by rw [one_div,inv_mul_eq_div];exact h₄)
  have h2 : v (2:PencilSource)=1 := secondAdic_nat_unit q 2 (by decide)
  have h3 : v (3:PencilSource)=1 := secondAdic_nat_unit q 3 (by decide)
  have h8 : v (8:PencilSource)=1 := secondAdic_nat_unit q 8 (by decide)
  obtain ⟨o,l,d,p,h,ho,hl,hd',hp',hh,he⟩ := hcoef 6 (by decide)
  have h6 := near_pair v z.t z.c actualSecondShiftedA z.f (z.s/z.t) o l d p h _
    h2 ht hc ha' (hf.trans h₁) ho hl hd' hp' hh he
  obtain ⟨o,l,d,p,h,ho,hl,hd',hp',hh,he⟩ := hcoef 5 (by decide)
  have h5 := near_pair v z.t z.c secondFiniteShiftedB u.g (u.r/z.t) o l d p h _
    h2 ht hc hb' (hg.trans h₂) ho hl hd' hp' hh he
  change v M=_ at hM
  change v N=_ at hN
  rw [hM] at h6
  rw [hN] at h5
  obtain ⟨hx,hx'⟩ := near_decouple v _ _ _ h3 h8 hα h6
  obtain ⟨hy,hy'⟩ := near_decouple v _ _ _ h3 h8 hβ h5
  exact ⟨hx,hy,hx',hy'⟩

#print axioms second_near_pair

end
end MultiplicationBudget.BReflection.Semilinear

