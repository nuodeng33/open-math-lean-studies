import FirstPoleOdd
import SixthBranchComplete
import SixthBranchFibers

/-! Remove the local packet-count assumption in the ordered degree
formula. The two remaining counts concern actual places with odd
residue degree. Their parities are left explicit. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Semilinear MF25.BGenericSquare StagesB
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 28000

attribute [local instance] SeriesContext.coeffField SeriesContext.overField
  SeriesContext.rational SeriesContext.coeffZero SeriesContext.overZero
  SeriesContext.closed SeriesContext.alg

theorem SeriesContext.original_counts (s : SeriesContext) :
    let := (seriesField s.ι s.inj).toAlgebra
    ∃ V : ValuationSubring s.E, CenteredAtZero V.valuation ∧
      Nat.card (NormalizedPacket V.valuation)=36 ∧ Nat.card (PacketSolutions V.valuation)=12 := by
  let := (seriesField s.ι s.inj).toAlgebra
  obtain ⟨v,h,n⟩ := s.packet36
  exact ⟨v,h,n,(packet_twelve_iff v.valuation).mpr n⟩

theorem degree_from_two_counts (i : Fintype FirstPlaces) (j : Fintype SecondPlaces) :
    OrderedB.N % 2 = ((firstOddPoles i).card + (secondOddPoles j).card) % 2 := by
  let s := originalContext
  let := (seriesField s.ι s.inj).toAlgebra
  obtain ⟨v,h,n,_⟩ := s.original_counts
  have t := odd_places_formula h i j
  rw [n] at t
  omega

theorem real_fiber_counts (i : Fintype FirstPlaces) (j : Fintype SecondPlaces)
    (y : OrderedB.Slots ℝ) (h : ReflectionB.Ordinary y) :
    Nat.card (ReflectionB.Fiber y) % 2 =
      ((firstOddPoles i).card + (secondOddPoles j).card) % 2 :=
  h.parity.trans (degree_from_two_counts i j)

theorem ordered_even_iff (i : Fintype FirstPlaces) (j : Fintype SecondPlaces) :
    Even OrderedB.N ↔ (firstOddPoles i).card%2=(secondOddPoles j).card%2 := by
  rw [Nat.even_iff,degree_from_two_counts i j]
  omega

#print axioms SeriesContext.original_counts
#print axioms degree_from_two_counts
#print axioms real_fiber_counts
#print axioms ordered_even_iff
end
end MultiplicationBudget.BReflection.GeometricMass
