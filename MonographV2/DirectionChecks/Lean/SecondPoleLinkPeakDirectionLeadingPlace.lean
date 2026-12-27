import SecondPoleLinkPeakDirectionRoot
import SecondPoleLinkPeakDirectionAffine
import SecondPoleLinkPeakDirectionLink

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open MultiplicationBudget.BReflection.GeometricMass.Peak

/-- Clear denominators in the original characteristic-zero field before
using the additional algebra instance carried by a place above 31. -/
theorem integral_point {K : Type} [Field K] [CharZero K] (p : leadingPoint K) :
    ∃ x : Fin 11→K,(x 7≠0 ∨ x 8≠0 ∨ x 9≠0) ∧ (∀ j,evalTerms (polys j) x=0) := by
  obtain ⟨x,e,k⟩ := from_leading p
  exact ⟨fun i=>x i.val,k,integral_eq x e⟩

theorem place_of_leading (h : At31 leadingPoint) : Place := by
  cases h with
  | intro L _ v _ _ _ _ hc h3 h6 hd p =>
    obtain ⟨x,k,e⟩ := integral_point p
    exact normalize_main v x k e hc h3 h6 hd

#print axioms integral_point
#print axioms place_of_leading

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
