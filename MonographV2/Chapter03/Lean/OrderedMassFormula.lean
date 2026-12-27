import FirstRank.Mass
import ActualSecondMass
import PencilTwist.Conclude
import ReflectionB.Main

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

/-- Infinite places with fixed residue action, before any partition into
weight charts. Both the unscaled source and the prime depend on the pencil. -/
def physicalPoleMass (c : Level) (f : Fin 31 → PolySource)
    (hs : Function.Injective (familySpecial f))
    (hS : ∀ i, polynomialSign P31 (f i) = f i) (ι : Fintype (PencilPrimes f hs)) : ℕ :=
  letI := pencilBaseAlgebra f (polySub_injective f hs)
  letI := ι
  let good := fun q : PencilPrimes f hs => actualGood f hs hS q ∧ ¬actualUnscaledFinite c f hs q
  letI : DecidablePred good := Classical.decPred _
  ∑ q ∈ Finset.univ.filter good, q.val.ramificationIdx PencilBase * q.val.inertiaDeg PencilBase

theorem physicalPoleMass_mod (c : Level) (f : Fin 31 → PolySource)
    (hs : Function.Injective (familySpecial f))
    (hS : ∀ i, polynomialSign P31 (f i) = f i) (n d : ℕ)
    (H : actualRawMass c f hs hS n d) (ι : Fintype (PencilPrimes f hs)) :
    n%2 = (d + physicalPoleMass c f hs hS ι)%2 := by
  obtain ⟨i,h⟩ := H
  rw [Subsingleton.elim ι i]
  exact h

abbrev I₁ := physicalPoleMass src₁ familyOne familyOne_special (family₁_sign_fixed _)
abbrev I₂ := physicalPoleMass src₂ familyTwo familyTwo_special (family₂_sign_fixed _)

/-- Two independent integral closures and two distinct choices of primes.
No valuation from a finite-field transfer appears in either sum. -/
theorem ordered_degree_mod_poles :
    ∃ i : Fintype (PencilPrimes familyOne familyOne_special),
    ∃ j : Fintype (PencilPrimes familyTwo familyTwo_special),
    OrderedB.N % 2 = (I₁ i + I₂ j) % 2 := by
  obtain ⟨i,hi⟩ := actualFirst_original_mass
  obtain ⟨j,hj⟩ := actualSecond_original_mass
  refine ⟨i,j,?_⟩
  change OrderedB.N % 2 = (Module.finrank (K actualG0Family) (L 31) + I₁ i) % 2 at hi
  change Module.finrank (K actualG0Family) (L 31) % 2 =
    (Module.finrank (K MF25.BQuarterTwist.actualHFamily) (L 31) + I₂ j) % 2 at hj
  have he := Nat.even_iff.mp PencilTwist.d00_even
  omega

/-- An odd total mass may involve several places. The hypotheses here
concern the sums, allowing individual branches of odd weight. -/
theorem real_parity_of_pole_masses (h₁ : ∀ i, Even (I₁ i)) (h₂ : ∀ j, Even (I₂ j)) :
    Even OrderedB.N ∧ ∀ y : OrderedB.Slots ℝ, ReflectionB.Ordinary y →
      Even (Nat.card (ReflectionB.Fiber y)) := by
  obtain ⟨i,j,h⟩ := ordered_degree_mod_poles
  have hn : OrderedB.N % 2 = 0 := h.trans (Nat.even_iff.mp ((h₁ i).add (h₂ j)))
  exact ⟨Nat.even_iff.mpr hn,fun _ hy => Nat.even_iff.mpr (hy.parity.trans hn)⟩

#print axioms ordered_degree_mod_poles
#print axioms real_parity_of_pole_masses
end
end MultiplicationBudget.BReflection.Semilinear
