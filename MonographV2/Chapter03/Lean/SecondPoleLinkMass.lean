import OrderedMassFormula
import SecondPoleLinkPrime
import SecondPoleLinkBase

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


def secondPole (q : SecondActualPrime) :=
  secondGood q ∧ ¬actualUnscaledFinite src₂ familyTwo familyTwo_special q

def secondPoles (ι : Fintype SecondActualPrime) : Finset SecondActualPrime :=
  letI := ι
  letI : DecidablePred secondPole := Classical.decPred _
  Finset.univ.filter secondPole

@[simp] theorem mem_secondPoles (ι : Fintype SecondActualPrime) (q : SecondActualPrime) :
    q ∈ secondPoles ι ↔ secondPole q := by
  let _ := ι
  let _ : DecidablePred secondPole := Classical.decPred _
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ q))

/-- Keep only the places with odd residue degree. The first pencil does
not enter this definition or the following count. -/
def secondOddPoles (ι : Fintype SecondActualPrime) : Finset SecondActualPrime :=
  (secondPoles ι).filter fun q => secondInertia q % 2 = 1

theorem mem_secondOddPoles (ι : Fintype SecondActualPrime) (q : SecondActualPrime) :
    q ∈ secondOddPoles ι ↔ secondPole q ∧ Odd (secondInertia q) := by
  unfold secondOddPoles
  rw [Finset.mem_filter,mem_secondPoles,←Nat.not_even_iff_odd,Nat.even_iff]
  exact and_congr_right fun _ => by omega

theorem I₂_mod_count (ι : Fintype SecondActualPrime) :
    I₂ ι % 2 = (secondOddPoles ι).card % 2 := by
  change (∑ q ∈ secondPoles ι, secondRamification q * secondInertia q) % 2 = _
  exact SecondPole.weighted_parity_count (secondPoles ι)
    (fun q => secondRamification q) (fun q => secondInertia q)
    (fun q hq => second_good_ramification_odd q ((mem_secondPoles ι q).mp hq).1)

theorem I₂_even_iff_count (ι : Fintype SecondActualPrime) :
    Even (I₂ ι) ↔ Even (secondOddPoles ι).card := by
  rw [Nat.even_iff,Nat.even_iff,I₂_mod_count]

theorem I₂_odd_witness (ι : Fintype SecondActualPrime) (h : Odd (I₂ ι)) :
    ∃ q : SecondActualPrime, secondPole q ∧ Odd (secondRamification q) ∧
      Odd (secondInertia q) := by
  have hn : (secondOddPoles ι).Nonempty := by
    apply Finset.card_pos.mp
    have hne : ¬ Even (secondOddPoles ι).card :=
      fun hh => Nat.not_even_iff_odd.mpr h ((I₂_even_iff_count ι).mpr hh)
    rw [Nat.even_iff] at hne
    omega
  obtain ⟨q,hq⟩ := hn
  obtain ⟨hp,hf⟩ := (mem_secondOddPoles ι q).mp hq
  exact ⟨q,hp,second_good_ramification_odd q hp.1,hf⟩

/-- Match the reduced count with the first-specialized degree, without
assuming the parity of either pencil. -/
theorem d₀_mod_second_odd_places (ι : Fintype SecondActualPrime) :
    Module.finrank (K actualG0Family) (L 31) % 2 = (secondOddPoles ι).card % 2 := by
  have h := physicalPoleMass_mod _ _ _ _ _ _ actualSecond_original_mass ι
  change Module.finrank (K actualG0Family) (L 31) % 2 =
    (Module.finrank (K MF25.BQuarterTwist.actualHFamily) (L 31)+I₂ ι)%2 at h
  have hd := Nat.even_iff.mp PencilTwist.d00_even
  rw [Nat.add_mod,hd,zero_add,Nat.mod_mod,I₂_mod_count] at h
  exact h

#print axioms d₀_mod_second_odd_places
#print axioms secondPole
#print axioms secondPoles
#print axioms secondOddPoles
#print axioms I₂_mod_count
#print axioms I₂_even_iff_count
#print axioms I₂_odd_witness

end
end MultiplicationBudget.BReflection.Semilinear

