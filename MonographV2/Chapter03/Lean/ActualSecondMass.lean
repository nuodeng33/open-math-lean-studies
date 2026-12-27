import ActualSecondFinite
import RawMassShared
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
noncomputable section

theorem actualSecond_raw_iff_normalized (q:PencilPrimes familyTwo familyTwo_special)
    (hgood:actualGood familyTwo familyTwo_special (family₂_sign_fixed _) q) :
    actualUnscaledFinite src₂ familyTwo familyTwo_special q ↔ normalizedFinite familyTwo familyTwo_special q :=
  ⟨actualSecond_finite_normalized q hgood,normalizedFinite_unscaled src₂ familyTwo familyTwo_special q⟩

/-- Original second reduction, with the physical unscaled source poles. -/
theorem actualSecond_original_mass :
    actualRawMass src₂ familyTwo familyTwo_special (family₂_sign_fixed _)
      (Module.finrank (K actualG0Family) (L 31))
      (Module.finrank (K MF25.BQuarterTwist.actualHFamily) (L 31)) :=
  actualRawMass_of_normalized _ _ _ _ _ _ actualSecond_raw_iff_normalized actualSecond_normalized_mass

#print axioms actualSecond_original_mass
end
end MultiplicationBudget.BReflection.Semilinear
