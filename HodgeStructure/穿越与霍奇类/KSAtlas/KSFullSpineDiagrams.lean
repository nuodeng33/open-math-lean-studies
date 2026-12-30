import KSFullRidgeMiddle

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

abbrev PB := PairFibre →ₗ[ℂ] ℂ
abbrev PM := FourFibre →ₗ[ℂ] ℂ

/-- The two charts for the four middle gates agree by a direct
reindexing of bar vertices. This fixes a single arrow at each edge. -/
def positive : Diagram PairFibre FourFibre PairFibre where
  a i z := start (label i) (reduces z (!i) (initial X z i))
  b p i z := out (emits z i (entry X z 4 i p i))
  c p j z :=
    let y := move 4 5 z
    (into (receives y j (KSAssembly.exit X y 5 j p j))).comp (switch 4 5)
  d j z :=
    let y := move 4 5 z
    endAt (label j) (inserts y j (KSAssembly.final X y j))

def negative : Diagram PB PM PB where
  a i z := start (label i) (reduces z (!i) (KSAssembly.final X z i))
  b p i z := out (emits z i (turnedC X z 5 i p i))
  c p j z :=
    let y := move 5 4 z
    (into (receives y j (turnedB X y 4 j p j))).comp (switch 5 4)
  d j z :=
    let y := move 5 4 z
    endAt (label j) (inserts y j (turnedA X y j))

end
end KSSpine