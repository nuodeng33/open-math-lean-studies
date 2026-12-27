import SecondPoleLinkOrdinary
import SecondPoleLinkRows
import SecondFiniteActualFinitePolarExclusion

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


def secondCompactBand (q : SecondActualPrime) : Prop :=
  let v := secondV q
  let w := secondOriginalEvenRow
  v w.a ≤ 1 ∧ v w.d ≤ 1 ∧ v w.f ≤ 1 ∧ v w.s ≤ 1 ∧ v w.t ≤ 1 ∧ v w.c ≤ 1

def secondFirstDirectionPole (q : SecondActualPrime) : Prop :=
  let v := secondV q
  let u := secondOriginalOddRow
  1 < v u.b ∨ 1 < v u.g ∨ 1 < v u.r

theorem second_band_even_bounds (q : SecondActualPrime)
    (hq : actualGood familyTwo familyTwo_special (family₂_sign_fixed _) q)
    (hb : secondCompactBand q) :
    secondV q secondOriginalEvenRow.x ≤ 1 ∧ secondV q secondOriginalEvenRow.u ≤ 1 := by
  obtain ⟨ha,hd,hf,hs,ht,hc⟩ := hb
  have he := secondFinite_actual_finite_polar_excluded q hq ha hd hf hs ht hc
  exact ⟨le_of_not_gt (fun h => he (Or.inl h)),le_of_not_gt (fun h => he (Or.inr h))⟩

/-- Precisely characterize the remaining poles in the bounded region.
The quantifier ranges over actual primes with fixed residue action. -/
theorem second_in_band_iff (q : SecondActualPrime)
    (hq : actualGood familyTwo familyTwo_special (family₂_sign_fixed _) q)
    (hb : secondCompactBand q) :
    ¬actualUnscaledFinite src₂ familyTwo familyTwo_special q ↔ secondFirstDirectionPole q := by
  obtain ⟨hx,hu⟩ := second_band_even_bounds q hq hb
  obtain ⟨ha,hd,hf,hs,ht,hc⟩ := hb
  have hrows := second_eleven_finite_iff q
  dsimp only at hrows
  rw [hrows]
  constructor
  · intro h
    by_contra htup
    have hn := not_or.mp htup
    have hgr := not_or.mp hn.2
    exact h ⟨ha,hd,hf,hs,ht,hc,hx,hu,le_of_not_gt hn.1,le_of_not_gt hgr.1,le_of_not_gt hgr.2⟩
  rintro h ⟨_,_,_,_,_,_,_,_,hb',hg,hr⟩
  rcases h with h|h|h
  · exact h.not_ge hb'
  · exact h.not_ge hg
  exact h.not_ge hr

local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource

theorem second_first_even_integral (q : SecondActualPrime)
    (hq : actualGood familyTwo familyTwo_special (family₂_sign_fixed _) q)
    (hb : secondCompactBand q) :
    ∀ j, src₁ j % 2 = 0 → secondV q (secondOriginalRawLabels j) ≤ 1 := by
  let _ : q.val.IsPrime := q.property.1
  let T := Localization.AtPrime q.val
  let _ : CommRing T := OreLocalization.instCommRing (R:=integralClosure PencilBase PencilSource)
    (S:=q.val.primeCompl)
  let _ : Algebra ℚ T := ((algebraMap PencilBase T).comp (algebraMap ℚ PencilBase)).toAlgebra
  have hzero : secondV q 0 ≤ 1 := by rw [map_zero];exact zero_le
  obtain ⟨hx,hu⟩ := second_band_even_bounds q hq hb
  obtain ⟨ha,hd,hf,hs,ht,hc⟩ := hb
  obtain ⟨_,hB,_,_,hG,_,_,_,_,_,hR⟩ := second_original_colors
  refine second_raw_first_bounds (secondV q) (primeToField q.val)
    (second_scalar_local_iff q) (second_target_integral q) ?_
  exact ⟨ha,by rw [hB];exact hzero,hd,hf,by rw [hG];exact hzero,hx,ht,hu,hc,hs,by rw [hR];exact hzero⟩

theorem second_band_finite (q : SecondActualPrime) (hq : secondGood q)
    (hb : secondCompactBand q) : actualUnscaledFinite src₂ familyTwo familyTwo_special q :=
  second_ordinary_finite q hq (second_first_even_integral q hq hb)

#print axioms second_first_even_integral
#print axioms second_band_finite
#print axioms secondCompactBand
#print axioms secondFirstDirectionPole
#print axioms second_band_even_bounds
#print axioms second_in_band_iff

end
end MultiplicationBudget.BReflection.Semilinear

