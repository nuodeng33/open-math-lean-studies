import KSFullVisibleRows

namespace KSVisible
open KSHit KSChannel
open scoped Matrix Manifold ContDiff
noncomputable section

open KSLocal (Reflection)
open KSSpine (positive negative locations)
variable {L : KSSeed.LatticeMap} (X : KSSingle.Twelve L)

theorem forward : allProducts 4 5 (positive X) Reflection.which := by
  obtain ⟨u,v,w⟩ := KSReadout.forward X
  refine ⟨?_,?_,?_⟩
  · intro p i z e
    rw [KSSpine.opening]
    cases i
    · exact start _ _ _ (u p).1 e
    exact start _ _ _ (u p).2.1 e
  · intro i j p z e
    let k := Reflection.which i j
    have h := v i j
    rw [KSSpine.diagonal]
    cases p
    · exact transported 4 5 k false i j z _ (locations i j).1 (locations i j).2 h.1 e
    exact transported 4 5 k false i j z _ (locations i j).1 (locations i j).2 h.2.1 e
  intro p j z e
  rw [KSSpine.closing]
  cases j
  · exact post _ _ _ _ (w p).1 e
  exact post _ _ _ _ (w p).2.1 e

theorem direct : singles 4 5 (positive X) :=
  factors 4 5 _ _ (forward X) (KSSpine.direct X) (KSChannel.forward X)

end
end KSVisible