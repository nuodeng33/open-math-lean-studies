import KSFullPushLegs

namespace KSPush
open KSUnary KSOperator KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Lift Cell admissible incoming outgoing ambient)
open KSDeck (Γ V slots)
open KSLocal (Reflection)
open KSPaths (opening closing pathA pathB pathC oppositeA oppositeB oppositeC)
open KSDg (full)
variable {L : KSSeed.LatticeMap} (X : KSSingle.Twelve L)
    (m : Γ) (z : V) {n : ℕ} (w : Cell n)

theorem twoA (p i : Bool) :
    sourceMap (R:=ℂ) (read (ambient L (admissible 4) p) m z (pathA X p i) w) =
      full (KSDg.first (R:=ℂ) (!i)) fromOne (a X m z i)
        (b X m z 4 (!(!i)) p i) n (word w) :=
  fromDouble (incoming L (admissible 4) i) (ambient L (admissible 4) p) m z w
    (openingA X m z p i) (openingB X m z p i)

theorem twoB (i j p : Bool) :
    let k := Reflection.which i j
    middleMap (read (KSPlane.between L (admissible k) i j) m z (pathB X i j p) w) =
      full fromOne intoOne (b X m z k false p i) (c X m z k true p j) n (word w) := by
  intro k
  exact viaAmbient (incoming L (admissible k) i) (ambient L (admissible k) p)
    (outgoing L (admissible k) j) m z w (b:=false)
      (middleB X m z i j p) (middleC X m z i j p)

theorem twoC (p i : Bool) :
    targetMap (read (KSPlane.pairing L (admissible 5) p) m z (pathC X p i) w) =
      full intoOne (KSDg.last i) (c X m z 5 i p i) (d X m z i) n (word w) :=
  toDouble (ambient L (admissible 5) p) (outgoing L (admissible 5) i) m z w
    (closingC X m z p i) (closingD X m z p i)

end
end KSPush