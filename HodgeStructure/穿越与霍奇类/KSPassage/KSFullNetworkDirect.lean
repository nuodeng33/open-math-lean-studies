import KSFullNetworkActions

namespace KSNetwork
open KSTranslate
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ PairFibre FourFibre)
open KSSeed (LatticeMap)
open KSPlane (admissible ambient)
open KSSpine (positive negative PB PM)
open KSPush (dual)
open KSSingle (move)
variable {L : LatticeMap} (X : KSSingle.Twelve L)

theorem directEdges : compatible 4 5 (direct L) (positive X) := by
  obtain ⟨g,w,_⟩ := KSFactors.active X
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have q := KSEquiv.left (!i) _ _ (w.1 i)
    rw [Bool.not_not] at q
    exact q
  · intro p i
    have q := g.1 p i
    rw [Bool.not_not] at q
    have r := KSEquiv.first i _ _ _ q.1
      (fun z => KSAssembly.fixedIn X z 4 i p i)
    exact r
  · intro p j
    have r := KSTransition.pass 4 5 j (KSSheet.fullAmbient L 4 5 p) _
      (g.2.1 p j).2.1 (fun z => KSAssembly.fixedOut X z 5 j p j)
    exact r
  intro j
  exact transport 4 5 (KSEquiv.right j _ _ (w.2.2.1 j))

end
end KSNetwork