import KSFullLeadingDirect

namespace KSLeading
open KSKoszul KSUnary KSShift
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period)
open KSPlane (reset Lift)
open KSBlock (index residual)
open KSUniform (labels)
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
open KSDeck (planeMap)
open KSReframe (simple)
open KSChannel (input mid)
open KSBlock (defaultD)
open KSRidge (Diagram left right)
open KSHit (sees)
open KSSingle (move)
open KSStalk (enterNonzero leaveNonzero)
open KSAssembly (entry exit turnedC turnedB)
open KSSpine (positive negative)
variable {L : KSSeed.LatticeMap} (u : KSSingle.Twelve L)

theorem transposeB (p i : Bool) (z : V) (j : Period) (h : j ∈ labels z i) :
    Bright (turnedB u z 4 i p i (index i j)) := by
  let y := KSTurn.transpose (KSDeck.incoming L (KSDeck.slots 4) i)
    (KSDeck.ambient L (KSDeck.slots 4) p)
  exact transferred y.lin y.faithful (actualB u p i z j h)

theorem transposeC (p i : Bool) (z : V) (j : Period) (h : j ∈ labels z i) :
    Bright (turnedC u z 5 i p i (index i j)) := by
  let y := KSTurn.transpose (KSDeck.ambient L (KSDeck.slots 5) p)
    (KSDeck.outgoing L (KSDeck.slots 5) i)
  exact transferred y.lin y.faithful (actualC u p i z j h)

theorem backward : inside 5 4 (negative u) := by
  constructor
  · intro p i z h
    obtain ⟨j,l⟩ := (KSUniform.onto z i 5).mpr h
    exact emitter (turnedC u z 5 i p i) z i j l (transposeC u p i z j l)
  intro p i z h
  let y := move 5 4 z
  rw [←KSProjection.move 5 4] at h
  obtain ⟨j,l⟩ := (KSUniform.onto y i 4).mpr h
  exact corrected (turnedB u y 4 i p i) y i 5 4 j l (transposeB u p i y j l)

end
end KSLeading