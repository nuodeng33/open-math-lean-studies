import FirstRank.Finite
import RawMassShared
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
noncomputable section

theorem actualFirst_raw_iff_normalized (q:PencilPrimes familyOne familyOne_special)
    (hgood:actualGood familyOne familyOne_special (family₁_sign_fixed _) q) :
    actualUnscaledFinite src₁ familyOne familyOne_special q ↔ normalizedFinite familyOne familyOne_special q :=
  ⟨actualFirst_finite_normalized q hgood,normalizedFinite_unscaled src₁ familyOne familyOne_special q⟩

/-- Original first reduction, with the physical unscaled source poles. -/
theorem actualFirst_original_mass :
    actualRawMass src₁ familyOne familyOne_special (family₁_sign_fixed _)
      OrderedB.N (Module.finrank (K actualG0Family) (L 31)) :=
  actualRawMass_of_normalized _ _ _ _ _ _ actualFirst_raw_iff_normalized actualFirst_normalized_mass

#print axioms actualFirst_original_mass
end
end MultiplicationBudget.BReflection.Semilinear
