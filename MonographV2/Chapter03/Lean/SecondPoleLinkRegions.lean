import SecondPoleLinkMass
import SecondPoleLinkColumnB
import SecondPoleLinkNearEnd
import SecondPoleLinkPrime
import SecondPoleLinkConstant
import SecondPoleLinkFinite
import SecondPoleLinkShift

/-! Exact reduction of the second-pole parity after excluding the finite band. -/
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


/-- High pole, shift beyond max(1,t), pole in t, or pole in c. -/
def secondRemaining (q : SecondActualPrime) : Prop :=
  let v := secondV q
  let z := secondOriginalEvenRow
  if v z.a ≤ 1 ∧ v z.d ≤ 1 ∧ v z.f ≤ 1 then
    if v z.s ≤ max 1 (v z.t) then
      if v z.t ≤ 1 then
        if v z.c ≤ 1 then
          False
        else secondConstantFrame q
      else (v z.t)^2≤v z.c
    else secondShiftControl q
  else True

theorem second_remaining_iff (q : SecondActualPrime) (hq : secondGood q)
    (ho : Odd (secondInertia q)) :
    ¬actualUnscaledFinite src₂ familyTwo familyTwo_special q ↔ secondRemaining q := by
  unfold secondRemaining
  dsimp only
  constructor
  · intro h
    split
    · next hhi =>
        obtain ⟨ha,hd,hf⟩ := hhi
        split
        · next hs =>
            split
            · next ht =>
                rw [max_eq_left ht] at hs
                split
                · next hc =>
                    have hb : secondCompactBand q := ⟨ha,hd,hf,hs,ht,hc⟩
                    exact h (second_band_finite q hq hb)
                next hc => exact second_constant_pivots q hq ha hd hf hs ht (lt_of_not_ge hc)
            next ht =>
              have ht' := lt_of_not_ge ht
              rw [max_eq_right ht'.le] at hs
              by_cases hc : secondV q secondOriginalEvenRow.c≤secondV q secondOriginalEvenRow.t
              · exact (second_near_impossible q hq ha hd hf ht' hc hs).elim
              exact le_of_not_gt fun h' => Nat.not_even_iff_odd.mpr ho
                (second_middle_even q hq ha hd hf ht' (lt_of_not_ge hc) h' hs)
        next hs =>
          have h' := lt_of_not_ge hs
          exact second_escape_control q hd hf ((le_max_left _ _).trans_lt h')
    trivial
  intro hr hh
  obtain ⟨ha,hd,hf,hs,ht,hc,_⟩ := (second_eleven_finite_iff q).mp hh
  have high : secondV q secondOriginalEvenRow.a ≤ 1 ∧ secondV q secondOriginalEvenRow.d ≤ 1 ∧
      secondV q secondOriginalEvenRow.f ≤ 1 := ⟨ha,hd,hf⟩
  rw [ite_eq_left high,ite_eq_left (hs.trans (le_max_left 1 (secondV q secondOriginalEvenRow.t))),
    ite_eq_left ht,ite_eq_left hc] at hr
  exact hr

def secondRemainingSet (ι : Fintype SecondActualPrime) : Finset SecondActualPrime := by
  classical
  letI := ι
  exact Finset.univ.filter fun q : SecondActualPrime =>
    secondGood q ∧ Odd (secondInertia q) ∧ secondRemaining q

theorem secondRemainingSet_eq (ι : Fintype SecondActualPrime) :
    secondRemainingSet ι = secondOddPoles ι := by
  classical
  let _ := ι
  ext q
  rw [mem_secondOddPoles,secondRemainingSet,Finset.mem_filter,and_iff_right (Finset.mem_univ q)]
  constructor
  · rintro ⟨hq,ho,h⟩
    exact ⟨⟨hq,(second_remaining_iff q hq ho).mpr h⟩,ho⟩
  rintro ⟨⟨hq,h⟩,ho⟩
  exact ⟨hq,ho,(second_remaining_iff q hq ho).mp h⟩

theorem I₂_mod_remaining (ι : Fintype SecondActualPrime) :
    I₂ ι % 2 = (secondRemainingSet ι).card % 2 := by
  rw [secondRemainingSet_eq,I₂_mod_count]

#print axioms secondRemaining
#print axioms second_remaining_iff
#print axioms secondRemainingSet
#print axioms secondRemainingSet_eq
#print axioms I₂_mod_remaining

end
end MultiplicationBudget.BReflection.Semilinear

