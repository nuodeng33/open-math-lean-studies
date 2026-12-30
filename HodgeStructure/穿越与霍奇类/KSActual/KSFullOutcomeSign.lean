import KSFullOutcomeIndividual

namespace KSOutcome
open CategoryTheory KSSite KSWorld KSDetection
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ planeMap surface)
open KSSeed (Period)
open KSBlock (singleBar stage defaultD)
open KSChannel (beginAt endAt input mid output)
open KSRidge (B C P R Diagram left right last r)
open KSLevel (Weight)
open KSRegular (Model simple each)
open KSNetwork (Nodes regular compatible products)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]
variable {s t : Fin 6} {L : Diagram X Y Z} {N : Nodes X Y Z}

open KSDetection (root west center east endStage)
variable (h : regular s t N) (u : KSSheaf.diagram s t L) (v : compatible s t N L)

/-- The signs are put on the actual degree-one morphisms. For the
opposite diagram the middle sign sits on the other side. -/
def signed (flip : Bool) :=
  (∀ p, ShiftedHom.comp (α h u v false)
        (if flip && p then -β h u v p false else β h u v p false) (show (1:ℤ)+1=2 by decide) +
      ShiftedHom.comp (-α h u v true)
        (if flip && p then -β h u v p true else β h u v p true) (show (1:ℤ)+1=2 by decide) = 0) ∧
  (∀ i j, ShiftedHom.comp (β h u v false i) (γ h u v false j) (show (1:ℤ)+1=2 by decide) +
      ShiftedHom.comp (if flip then -β h u v true i else β h u v true i)
        (if flip then γ h u v true j else -γ h u v true j) (show (1:ℤ)+1=2 by decide) = 0) ∧
  ∀ p, ShiftedHom.comp (if (!flip) && p then -γ h u v p false else γ h u v p false)
        (δ h u v false) (show (1:ℤ)+1=2 by decide) +
      ShiftedHom.comp (if (!flip) && p then -γ h u v p true else γ h u v p true)
        (-δ h u v true) (show (1:ℤ)+1=2 by decide) = 0

end
end KSOutcome