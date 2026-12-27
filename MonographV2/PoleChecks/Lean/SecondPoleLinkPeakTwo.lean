import SecondPoleLinkPeakSixCritical
import SecondPoleLinkPeakSixMiddle
import SecondPoleLinkPeakPacketEnd
import SecondPoleLinkHighOnly

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakSixComplete1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakSixComplete2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakSixComplete3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakSixComplete4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakSixComplete5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakSixComplete6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakSixComplete7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakSixComplete8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakSixComplete9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


theorem second_no_six_band (q : SecondActualPrime) (hq : secondGood q) (m : secondSixBand q) :
    False := by
  obtain ⟨d,w⟩ := second_wide_exists q hq m
  exact d.impossible w m

theorem second_no_six_peak (q : SecondActualPrime) (hq : secondGood q)
    (ho : Odd (secondInertia q)) : ¬secondSixPeak q :=
  fun h=>second_no_six_band q hq (second_six_band (second_six_middle q ho h))

open scoped Classical in
theorem second_six_residual_empty (ι : Fintype SecondActualPrime) :
    (secondOddPoles ι).filter secondSixPeak=∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro q hq
  obtain ⟨hp,hs⟩ := Finset.mem_filter.mp hq
  obtain ⟨⟨h,_⟩,ho⟩ := (mem_secondOddPoles ι q).mp hp
  exact second_no_six_peak q h ho hs

open scoped Classical in
theorem I₂_mod_without_six (ι : Fintype SecondActualPrime) :
    let S := secondOddPoles ι
    I₂ ι % 2=((S.filter secondLowPeak).card+(S.filter secondTenPeak).card+
      (S.filter secondEightPeak).card)%2 := by
  have h := I₂_mod_four_regions ι
  dsimp only at h
  rw [second_six_residual_empty,Finset.card_empty,add_zero] at h
  exact h

#print axioms second_no_six_band
#print axioms second_no_six_peak
#print axioms second_six_residual_empty
#print axioms I₂_mod_without_six

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEnd1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEnd2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEnd3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEnd4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEnd5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEnd6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEnd7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEnd8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEnd9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


theorem second_low_odd_empty (ι : Fintype SecondActualPrime) :
    ∀ q ∈ secondOddPoles ι, ¬secondLowPeak q := by
  intro q h
  obtain ⟨⟨hq,hpole⟩,ho⟩ := (mem_secondOddPoles ι q).mp h
  exact (second_high_pole_iff q hq ho).mp hpole

open scoped Classical in
theorem I₂_mod_three_regions (ι : Fintype SecondActualPrime) :
    let S := secondOddPoles ι
    I₂ ι % 2=((S.filter secondTenPeak).card+(S.filter secondSixPeak).card+
      (S.filter secondEightPeak).card)%2 := by
  have empty : (secondOddPoles ι).filter secondLowPeak=∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro q hq
    exact second_low_odd_empty ι q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
  dsimp only
  have h := I₂_mod_four_regions ι
  dsimp only at h
  rw [empty,Finset.card_empty,zero_add] at h
  exact h

/-- Every odd total produces an original place and one of the three
scaled systems. Only the two radical choices use an algebraic closure.
The inertia and ramification conditions stay on the original place. -/
theorem I₂_peak_witness (ι : Fintype SecondActualPrime) (h : Odd (I₂ ι)) :
    let Ω := AlgebraicClosure PencilSource
    let f := algebraMap PencilSource Ω
    ∃ q : SecondActualPrime, secondGood q ∧ Odd (secondRamification q) ∧
      Odd (secondInertia q) ∧
      ((secondTenPeak q ∧
        (let A := secondOriginalEvenRow.a⁻¹
         secondV q A<1 ∧ ∃ B, B≠0 ∧ secondV q A≤secondV q B ∧
           PeakData (secondV q) (secondPeakLabels A B) (secondPeakInput A B) ∧
           (secondPeakInput A B).a.fst=1)) ∨
       (∃ (U : ValuationSubring Ω) (A B : Ω), PeakOver (secondV q) f U.valuation ∧
         A≠0 ∧ U.valuation A<1 ∧ B≠0 ∧ U.valuation A≤U.valuation B ∧
         PeakData U.valuation (secondPeakTargetAt f A B) (secondPeakInputAt f A B) ∧
         U.valuation (secondPeakInputAt f A B).a.fst<1 ∧
         ((secondSixPeak q ∧ A^3=(f secondOriginalEvenRow.f)⁻¹ ∧
           (secondPeakInputAt f A B).f.fst=1 ∧
           (U.valuation (secondPeakInputAt f A B).t.fst≤1 →
             U.valuation (secondPeakInputAt f A B).s.fst≤1)) ∨
          (secondEightPeak q ∧ A^2=(f secondOriginalEvenRow.d)⁻¹ ∧
            (secondPeakInputAt f A B).d.fst=1 ∧
            U.valuation (secondPeakInputAt f A B).f.fst<1)))) := by
  let Ω := AlgebraicClosure PencilSource
  let f := algebraMap PencilSource Ω
  obtain ⟨q,hp,hr,ho⟩ := I₂_odd_witness ι h
  have hl := second_low_odd_empty ι q ((mem_secondOddPoles ι q).mpr ⟨hp,ho⟩)
  refine ⟨q,hp.1,hr,ho,?_⟩
  rcases (second_growth_exact q).mp hl with ht|hs|he
  · exact Or.inl ⟨ht,second_peak_tenth q ht⟩
  · obtain ⟨U,A,B,hu,ha,h₀,h₁,h₂,h₃,H,ha',hf,hL⟩ := second_peak_sixth f q hs
    exact Or.inr ⟨U,A,B,hu,h₀,h₁,h₂,h₃,H,ha',Or.inl ⟨hs,ha,hf,hL⟩⟩
  obtain ⟨U,A,B,hu,ha,h₀,h₁,h₂,h₃,H,ha',hd,hf⟩ := second_peak_eighth f q he
  exact Or.inr ⟨U,A,B,hu,h₀,h₁,h₂,h₃,H,ha',Or.inr ⟨he,ha,hd,hf⟩⟩

#print axioms second_low_odd_empty
#print axioms I₂_mod_three_regions
#print axioms I₂_peak_witness

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakTwo1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakTwo2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakTwo3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakTwo4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakTwo5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakTwo6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakTwo7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakTwo8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakTwo9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open scoped Classical in
theorem I₂_mod_ten_eight (ι : Fintype SecondActualPrime) :
    let S := secondOddPoles ι
    I₂ ι % 2=((S.filter secondTenPeak).card+(S.filter secondEightPeak).card)%2 := by
  have h := I₂_mod_three_regions ι
  dsimp only at h
  rw [second_six_residual_empty,Finset.card_empty,add_zero] at h
  exact h

theorem I₂_peak_pair (ι : Fintype SecondActualPrime) (h : Odd (I₂ ι)) :
    ∃ q : SecondActualPrime, secondGood q ∧ Odd (secondRamification q) ∧
      Odd (secondInertia q) ∧ (secondTenPeak q ∨ secondEightPeak q) := by
  obtain ⟨q,hp,hr,ho⟩ := I₂_odd_witness ι h
  have hl := second_low_odd_empty ι q ((mem_secondOddPoles ι q).mpr ⟨hp,ho⟩)
  refine ⟨q,hp.1,hr,ho,?_⟩
  rcases (second_growth_exact q).mp hl with t|s|d
  · exact Or.inl t
  · exact (second_no_six_peak q hp.1 ho s).elim
  exact Or.inr d

#print axioms I₂_mod_ten_eight
#print axioms I₂_peak_pair

end
end MultiplicationBudget.BReflection.Semilinear
