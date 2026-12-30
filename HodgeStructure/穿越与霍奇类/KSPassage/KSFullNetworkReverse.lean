import KSFullNetworkDirect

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

theorem oppositeEdges : compatible 5 4 (opposite L) (negative X) := by
  obtain ⟨g,w,_⟩ := KSFactors.active X
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have q := KSEquiv.left (!i) _ _ (w.2.2.2 i)
    rw [Bool.not_not] at q
    exact q
  · intro p i
    have r := KSEquiv.first i _ _ _ (g.2.1 p i).2.2.1
      (fun z => KSAssembly.fixedC X z 5 i p i)
    exact r
  · intro p j
    have q := g.1 p j
    rw [Bool.not_not] at q
    have r := KSTransition.pass 5 4 j (KSTransition.dual 5 4
      (KSSheet.fullAmbient L 5 4 p)) _ q.2.2.2
      (fun z => KSAssembly.fixedB X z 4 j p j)
    exact r
  intro j
  exact transport 5 4 (KSEquiv.right j _ _ (w.2.1 j))

end
end KSNetwork