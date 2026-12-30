import KSFullSpineDiagrams

namespace KSSpine
open KSRidge KSBlock KSLane KSAssembly
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ PairFibre FourFibre)
open KSPlane (admissible incoming outgoing ambient)
open KSSingle (move)
open KSRecode (switch)
open KSArrow (firstMixed lastMixed firstEdge lastEdge)
open KSLocal (Reflection)
open KSPaths (pathA pathB pathC oppositeA oppositeB oppositeC)
open KSPush (dual)
variable {L : KSSeed.LatticeMap} (X : KSSingle.Twelve L)

theorem direct : Diagram.maps 4 5 (positive X) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i z
    have h := (KSAssembly.direct X z).1 false i
    unfold KSAssembly.first at h
    rw [Bool.not_not] at h
    exact h.1
  · intro p i z
    have h := (KSAssembly.direct X z).1 p i
    unfold KSAssembly.first at h
    rw [Bool.not_not] at h
    exact h.2.1
  · intro p j z
    exact KSPorts.before (KSPorts.full 4 5 FourFibre).law
      ((KSAssembly.direct X (move 4 5 z)).2.2 p j).1
  intro j z
  exact ((KSAssembly.direct X (move 4 5 z)).2.2 false j).2.1

theorem reverse : Diagram.maps 5 4 (negative X) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i z
    have h := (KSAssembly.opposite X z).2.2 false i
    unfold KSAssembly.first at h
    rw [Bool.not_not] at h
    exact h.1
  · intro p i z
    have h := (KSAssembly.opposite X z).2.2 p i
    unfold KSAssembly.first at h
    rw [Bool.not_not] at h
    exact h.2.1
  · intro p j z
    have h := (KSAssembly.opposite X (move 5 4 z)).1 p j
    unfold KSAssembly.last at h
    rw [Bool.not_not] at h
    exact KSPorts.before (KSPorts.full 5 4 PM).law h.1
  intro j z
  exact ((KSAssembly.opposite X (move 5 4 z)).1 false j).2.1

end
end KSSpine