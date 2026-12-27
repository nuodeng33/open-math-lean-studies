import ActualGoodPrime

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

def actualNormalizedMass (f : Fin 31 → PolySource) (hs : Function.Injective (familySpecial f))
    (hS : ∀ i, polynomialSign P31 (f i) = f i) (n d : ℕ) : Prop :=
  letI := pencilBaseAlgebra f (polySub_injective f hs)
  ∃ inst : Fintype (PencilPrimes f hs),
    letI := inst
    let G := fun q : PencilPrimes f hs => actualGood f hs hS q ∧ ¬normalizedFinite f hs q
    letI : DecidablePred G := Classical.decPred _
    n % 2 = (d + ∑ q ∈ Finset.univ.filter G,
      q.val.ramificationIdx PencilBase * q.val.inertiaDeg PencilBase) % 2

theorem actual_normalized_mass (f : Fin 31 → PolySource) (hs : Function.Injective (familySpecial f))
    (hS : ∀ i, polynomialSign P31 (f i) = f i) (n d : ℕ)
    (h : actualMassSplit f hs hS n d) : actualNormalizedMass f hs hS n d := by
  classical
  let := pencilBaseAlgebra f (polySub_injective f hs)
  obtain ⟨inst,he⟩ := h
  let := inst
  let G := actualGood f hs hS
  let F := fun q : PencilPrimes f hs => G q ∧ ¬normalizedFinite f hs q
  let : DecidablePred G := Classical.decPred _
  let : DecidablePred F := Classical.decPred _
  let : DecidableEq (PencilPrimes f hs) := Classical.decEq _
  have hset : (Finset.univ.filter G).erase (actualCenterPrime f hs) = Finset.univ.filter F := by
    ext q
    simp only [Finset.mem_erase,Finset.mem_filter,Finset.mem_univ,true_and,F,normalizedFinite_iff]
    exact and_comm
  change n % 2 = (d + ∑ q ∈ (Finset.univ.filter G).erase (actualCenterPrime f hs),
    q.val.ramificationIdx PencilBase * q.val.inertiaDeg PencilBase) % 2 at he
  rw [hset] at he
  exact ⟨inst,he⟩

theorem actualFirst_normalized_mass :
    actualNormalizedMass familyOne familyOne_special (family₁_sign_fixed _)
      OrderedB.N (Module.finrank (K actualG0Family) (L 31)) :=
  actual_normalized_mass _ _ _ _ _ actualFirst_mass_split

theorem actualSecond_normalized_mass :
    actualNormalizedMass familyTwo familyTwo_special (family₂_sign_fixed _)
      (Module.finrank (K actualG0Family) (L 31))
      (Module.finrank (K MF25.BQuarterTwist.actualHFamily) (L 31)) :=
  actual_normalized_mass _ _ _ _ _ actualSecond_mass_split

#print axioms actualFirst_normalized_mass
#print axioms actualSecond_normalized_mass
end
end MultiplicationBudget.BReflection.Semilinear
