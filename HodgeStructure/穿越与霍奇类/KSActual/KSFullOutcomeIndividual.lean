import KSFullOutcomeSurvival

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

def allArrows :=
  (∀ i, α h u v i ≠ 0) ∧ (∀ p i, β h u v p i ≠ 0) ∧
  (∀ p j, γ h u v p j ≠ 0) ∧ (∀ j, δ h u v j ≠ 0)

theorem individual (q : productsLive h u v) : allArrows h u v := by
  obtain ⟨a,_,c⟩ := q
  unfold opening at a
  unfold closing at c
  exact ⟨fun i e => (a false i) (by rw [e,ShiftedHom.zero_comp]),
    fun p i e => (a p i) (by rw [e,ShiftedHom.comp_zero]),
    fun p j e => (c p j) (by rw [e,ShiftedHom.zero_comp]),
    fun j e => (c false j) (by rw [e,ShiftedHom.comp_zero])⟩

end
end KSOutcome