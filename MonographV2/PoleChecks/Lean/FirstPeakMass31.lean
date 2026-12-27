import FirstPoleJointHigh
import FirstPoleBranchCount
import FirstPeakOddDirection31

/-! Count the first physical mass after removing the actual 36-element
normalized packet. An odd residue place supplies a single embedding and
a single scale for the remaining high-coefficient reduction. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Semilinear MF25.BGenericSquare StagesB
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 46000

attribute [local instance] SeriesContext.coeffField SeriesContext.overField
  SeriesContext.rational SeriesContext.coeffZero SeriesContext.overZero
  SeriesContext.closed SeriesContext.alg

theorem first_mass_mod_count (i : Fintype FirstPlaces) :
    I₁ i % 2 = (firstOddPoles i).card % 2 := by
  have h := physicalPoleMass_mod src₁ familyOne familyOne_special (family₁_sign_fixed _)
    _ _ actualFirst_original_mass i
  change OrderedB.N % 2 = (Module.finrank (K actualG0Family) (L 31) + I₁ i) % 2 at h
  let s := originalContext
  let := (seriesField s.ι s.inj).toAlgebra
  obtain ⟨v,hv,n,_⟩ := s.original_counts
  have g := retained_parity hv i
  rw [n] at g
  have e := retained_mod_count i
  omega

def HighAlternatives : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [Algebra PencilField K] [IsAlgClosed K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K} {ρ : K},
    CenteredAtZero A.valuation → supports A.valuation q σ →
    retainedAway q → Odd (firstInertia q) →
    Passage A.valuation (original K σ) ρ → ¬packet A.valuation (original K σ) →
    At31 tiedPoint ∨ At31 leadingPoint

theorem pole_of_high (h : HighAlternatives) (i : Fintype FirstPlaces)
    {q : FirstPlaces} (hq : q ∈ firstOddPoles i) :
    At31 tiedPoint ∨ At31 leadingPoint := by
  let s := originalContext
  let := (seriesField s.ι s.inj).toAlgebra
  obtain ⟨v,hv,_⟩ := s.original_counts
  obtain ⟨σ,hs,_,hn,ρ,hρ⟩ := odd_high (A:=v) hv i hq
  obtain ⟨hr,ho⟩ := (mem_firstOddPoles i q).mp hq
  exact h (A:=v) hv hs hr ho hρ hn

theorem even_of_no_odd (i : Fintype FirstPlaces)
    (h : ∀ q, q ∈ firstOddPoles i → False) : Even (I₁ i) := by
  have empty : firstOddPoles i = ∅ := Finset.eq_empty_of_forall_notMem h
  rw [Nat.even_iff,first_mass_mod_count i,empty,Finset.card_empty,Nat.zero_mod]

#print axioms first_mass_mod_count
#print axioms pole_of_high
#print axioms even_of_no_odd
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
