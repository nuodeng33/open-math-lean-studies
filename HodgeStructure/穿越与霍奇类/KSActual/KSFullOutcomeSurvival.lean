import KSFullOutcomeCompare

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

def productsLive :=
  (∀ p i, opening h u v p i ≠ 0) ∧
  (∀ i j p, crossing h u v i j p ≠ 0) ∧
  (∀ p j, closing h u v p j ≠ 0)

theorem lifts (k : Bool → Bool → Fin 6) (q : KSLanding.attained u k) : productsLive h u v := by
  let := HasDerivedCategory.standard (KSJet.Cat 0)
  have r : KSLanding.atOrigin u := q.2
  obtain ⟨_,_,_,_,_,a,b,c⟩ := r
  refine ⟨?_,?_,?_⟩
  · intro p i
    exact KSWorld.nonzero s (root h) (west h i) (center h p)
      (KSSheaf.a u i) (v.1 i) (u.1.1.1 i)
      (KSSheaf.b u p i) (v.2.1 p i) (u.1.1.2.1 p i) 0 (a p i)
  · intro i j p
    exact KSWorld.nonzero s (west h i) (center h p) (east h j)
      (KSSheaf.b u p i) (v.2.1 p i) (u.1.1.2.1 p i)
      (KSSheaf.c u p j) (v.2.2.1 p j) (u.1.1.2.2.1 p j) 0 (b i j p)
  intro p j
  exact KSWorld.nonzero s (center h p) (east h j) (endStage h)
    (KSSheaf.c u p j) (v.2.2.1 p j) (u.1.1.2.2.1 p j)
    (KSSheaf.d u j) (v.2.2.2 j) (u.1.1.2.2.2 j) 0 (c p j)

end
end KSOutcome