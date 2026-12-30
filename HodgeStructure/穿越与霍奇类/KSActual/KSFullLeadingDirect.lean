import KSFullLeadingVisible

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

def inside {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (s t : Fin 6) (l : Diagram X Y Z) :=
  (∀ p i z, simple s i (planeMap s z) →
    sees (input X) (left X i z) (defaultD Y) (l.b p i z)) ∧
  (∀ p i z, simple t i (planeMap s z) →
    sees (mid Y) (defaultD Y) (right s t Z i z) (l.c p i z))

theorem actualB (p i : Bool) (z : V) (j : Period) (h : j ∈ labels z i) :
    Bright (entry u z 4 i p i (index i j)) :=
  bright (KSSingle.entering L 4 p i) i (u.enter p i) 4 z j h (fun x => enterNonzero L x p i)

theorem actualC (p i : Bool) (z : V) (j : Period) (h : j ∈ labels z i) :
    Bright (exit u z 5 i p i (index i j)) :=
  bright (KSSingle.leaving L 5 p i) i (u.leave p i) 5 z j h (fun x => leaveNonzero L x p i)

theorem forward : inside 4 5 (positive u) := by
  constructor
  · intro p i z h
    obtain ⟨j,l⟩ := (KSUniform.onto z i 4).mpr h
    exact emitter (entry u z 4 i p i) z i j l (actualB u p i z j l)
  intro p i z h
  let y := move 4 5 z
  rw [←KSProjection.move 4 5] at h
  obtain ⟨j,l⟩ := (KSUniform.onto y i 5).mpr h
  exact corrected (exit u y 5 i p i) y i 4 5 j l (actualC u p i y j l)

end
end KSLeading