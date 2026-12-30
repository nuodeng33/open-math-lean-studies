import KSFullOutcomeSign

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

theorem cancel (q : paired h u v) (flip : Bool) : signed h u v flip := by
  obtain ⟨l,m,r⟩ := q
  unfold opening at l
  unfold crossing at m
  unfold closing at r
  refine ⟨?_,?_,?_⟩
  · intro p
    cases flip <;> cases p <;> simp [ShiftedHom.neg_comp,ShiftedHom.comp_neg,l]
  · intro i j
    cases flip <;> simp [ShiftedHom.neg_comp,ShiftedHom.comp_neg,m]
  intro p
  cases flip <;> cases p <;> simp [ShiftedHom.neg_comp,ShiftedHom.comp_neg,r]

def verified :=
  paired h u v ∧ productsLive h u v ∧ allArrows h u v ∧ ∀ flip, signed h u v flip

theorem finish (k : Bool → Bool → Fin 6) (q : KSDetection.complete h u v k)
    (w : KSLanding.attained u k) : verified h u v :=
  have e := squares h u v q.2.1
  have m := lifts h u v k w
  ⟨e,m,individual h u v m,cancel h u v e⟩

end
end KSOutcome