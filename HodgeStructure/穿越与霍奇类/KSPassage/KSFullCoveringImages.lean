import KSFullCoveringLater

namespace KSCovering
open KSSections KSSheaf
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period)
open KSBlock (singleBar stage defaultD)
open KSChannel (beginAt endAt input mid output)
open KSRidge (B C P R Diagram left right last r)
open KSLevel (Weight)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]
variable {s t : Fin 6} {L : Diagram X Y Z}

open KSRegular (Model simple each)
open KSRidge (here)
open KSPorts (onSupport)
open KSFibre (cannot)
variable (h : diagram s t L)

theorem pairs (k : Bool → Bool → Fin 6) (e : KSVisible.allProducts s t L k) :
    secondOrder s t L k := by
  obtain ⟨u,v,w⟩ := e
  refine ⟨?_,?_,?_⟩
  · intro p i z g
    exact KSFibre.obstruction source _ (u p i z g)
  · intro i j p z g
    exact KSFibre.obstruction (enters i) _ (v i j p z g)
  intro p j z g
  exact KSFibre.obstruction middle _ (w p j z g)

include h in
theorem singles (k : Bool → Bool → Fin 6) (e : secondOrder s t L k)
    (u : KSVisible.singles s t L) : firstOrder s t L := by
  constructor
  · intro z m
    obtain ⟨v,w⟩ := u.1 z m
    exact ⟨fun i => KSFibre.obstruction source _ (v i),
      fun p i => KSFibre.obstruction (enters i) _ (w p i)⟩
  intro z m
  refine ⟨fun p j => KSFibre.obstruction middle _ ((u.2 z m).1 p j),?_⟩
  intro j
  exact later middle (leaves s t j) (c h false j) (h.1.1.2.2.1 false j)
    (G:=L.d j) (e.2.2 false j z m)

end
end KSCovering