import KSFullVisibleForward

namespace KSVisible
open KSHit KSChannel
open scoped Matrix Manifold ContDiff
noncomputable section

open KSLocal (Reflection)
open KSSpine (positive negative locations)
variable {L : KSSeed.LatticeMap} (X : KSSingle.Twelve L)

def swap (i j : Bool) := Reflection.which j i

theorem backward : allProducts 5 4 (negative X) swap := by
  obtain ⟨u,v,w⟩ := KSReadout.backward X
  refine ⟨?_,?_,?_⟩
  · intro p i z e
    rw [KSSpine.openingDual]
    cases i
    · exact start _ _ _ (w p).1 e
    exact start _ _ _ (w p).2.1 e
  · intro j i p z e
    let k := Reflection.which i j
    have h := v i j
    rw [KSSpine.diagonalDual]
    cases p
    · exact transported 5 4 k true j i z _ (locations i j).2 (locations i j).1 h.1 e
    exact transported 5 4 k true j i z _ (locations i j).2 (locations i j).1 h.2.1 e
  intro p j z e
  rw [KSSpine.closingDual]
  cases j
  · exact post _ _ _ _ (u p).1 e
  exact post _ _ _ _ (u p).2.1 e

theorem reverse : singles 5 4 (negative X) :=
  factors 5 4 _ _ (backward X) (KSSpine.reverse X) (KSChannel.backward X)

end
end KSVisible