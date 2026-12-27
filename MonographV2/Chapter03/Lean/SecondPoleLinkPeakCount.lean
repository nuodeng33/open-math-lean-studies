import SecondPoleLinkPeakShape
import SecondPoleLinkRows

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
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
local instance (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


def secondLowPeak (q : SecondActualPrime) : Prop :=
  let z := secondOriginalEvenRow
  let v := secondV q
  v z.a≤1 ∧ v z.d≤1 ∧ v z.f≤1

def secondTenPeak (q : SecondActualPrime) : Prop :=
  let v := secondV q
  let z := secondOriginalEvenRow
  peakTen (v z.a) (v z.d) (v z.f)

def secondSixPeak (q : SecondActualPrime) : Prop :=
  let v := secondV q
  let z := secondOriginalEvenRow
  peakSix (v z.a) (v z.d) (v z.f)

def secondEightPeak (q : SecondActualPrime) : Prop :=
  let v := secondV q
  let z := secondOriginalEvenRow
  peakEight (v z.a) (v z.d) (v z.f)

theorem second_growth_exact (q : SecondActualPrime) :
    ¬secondLowPeak q ↔ secondTenPeak q ∨ secondSixPeak q ∨ secondEightPeak q := by
  constructor
  · exact peak_growth _ _ _
  intro h h'
  rcases h with h|h|h
  · exact h.1.not_ge h'.1
  · exact h.1.not_ge h'.2.2
  exact h.1.not_ge h'.2.1

/-- A divergent high coordinate witnesses a genuine pole on the
normalization, even before imposing the fixed-residue condition. -/
theorem second_growth_pole (q : SecondActualPrime) (h : ¬secondLowPeak q) :
    ¬actualUnscaledFinite src₂ familyTwo familyTwo_special q := by
  intro e
  have a := (second_eleven_finite_iff q).mp e
  exact h ⟨a.1,a.2.1,a.2.2.1⟩

open scoped Classical in
theorem second_growth_split (S : Finset SecondActualPrime) :
    S.card=(S.filter secondLowPeak).card+(S.filter secondTenPeak).card+
      (S.filter secondSixPeak).card+(S.filter secondEightPeak).card := by
  rw [Finset.card_filter,Finset.card_filter,Finset.card_filter,Finset.card_filter,
    ←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  have he : S.card=∑ _q ∈ S, (1:ℕ) := by simp
  rw [he]
  apply Finset.sum_congr rfl
  intro q _
  have nd : (secondTenPeak q → ¬secondSixPeak q ∧ ¬secondEightPeak q) ∧
      (secondSixPeak q → ¬secondEightPeak q) := peak_disjoint _ _ _
  by_cases h : secondLowPeak q
  · have hn : ¬(secondTenPeak q ∨ secondSixPeak q ∨ secondEightPeak q) :=
      fun hh=>((second_growth_exact q).mpr hh) h
    simp only [not_or] at hn
    simp [h,hn.1,hn.2.1,hn.2.2]
  rw [ite_eq_right h,zero_add]
  rcases (second_growth_exact q).mp h with t|s|e
  · simp [t,(nd.1 t).1,(nd.1 t).2]
  · simp [s,show ¬secondTenPeak q from fun t=>(nd.1 t).1 s,nd.2 s]
  simp [e,show ¬secondTenPeak q from fun t=>(nd.1 t).2 e,
    show ¬secondSixPeak q from fun s=>nd.2 s e]

/- Count inside the actual odd-inertia poles, retaining the low
complement until the displacement and terminal arguments remove it. -/
open scoped Classical in
theorem I₂_mod_four_regions (ι : Fintype SecondActualPrime) :
    let S := secondOddPoles ι
    I₂ ι % 2=((S.filter secondLowPeak).card+(S.filter secondTenPeak).card+
      (S.filter secondSixPeak).card+(S.filter secondEightPeak).card)%2 := by
  dsimp only
  rw [I₂_mod_count,second_growth_split]

#print axioms secondLowPeak
#print axioms secondTenPeak
#print axioms secondSixPeak
#print axioms secondEightPeak
#print axioms second_growth_exact
#print axioms second_growth_pole
#print axioms second_growth_split
#print axioms I₂_mod_four_regions

end
end MultiplicationBudget.BReflection.Semilinear
