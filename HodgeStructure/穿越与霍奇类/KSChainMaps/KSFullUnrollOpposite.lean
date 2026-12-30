import KSFullUnrollForward

namespace KSUnroll
open KSUnary KSOperator KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Lift Cell admissible incoming outgoing ambient)
open KSDeck (Γ V slots)
open KSLocal (Reflection)
open KSPaths (opening closing pathA pathB pathC oppositeA oppositeB oppositeC)
open KSDg (full)
variable {L : KSSeed.LatticeMap} (X : KSSingle.Twelve L)
    (m : Γ) (z : V) (n : ℕ) (s : Word)
open KSInflate (read)
open KSPush (a b c d dual convert reverseVector reverseScalar reverseMap
    openingA openingB middleB middleC closingC closingD)


open KSTurn (transpose evaluation)

theorem backA (p i : Bool) :
    targetMap (read (dual (dual (ambient L (admissible 4) p))) m z (oppositeA X p i) n s) =
      full intoOne (KSDg.last i)
        (convert (transpose (KSDeck.incoming L (KSDeck.slots 4) i) (KSDeck.ambient L (KSDeck.slots 4) p))
          (b X m z 4 (!(!i)) p i))
        (convert (KSTurn.evaluation (KSDeck.incoming L (KSDeck.slots 4) i)) (a X m z i)) n s := by
  let T := incoming L (admissible 4) i
  let S := ambient L (admissible 4) p
  have x := reverseMap T S m z (x:=(opening X p i).2) (openingB X m z p i)
  have y := reverseVector T m z (x:=(opening X p i).1) (openingA X m z p i)
  cases i
  · exact toDouble (dual S) (dual T) m z n s (b:=false) x y
  exact toDouble (dual S) (dual T) m z n s (b:=true) x y

theorem backB (i j p : Bool) :
    let k := Reflection.which i j
    let T := incoming L (admissible k) i
    let Q := outgoing L (admissible k) j
    middleMap (invert (read ((dual Q).hom (dual T)) m z (oppositeB X i j p) n s)) =
      full fromOne intoOne
        (convert (transpose (KSDeck.ambient L (KSDeck.slots k) p) (KSDeck.outgoing L (KSDeck.slots k) j))
          (c X m z k true p j))
        (convert (transpose (KSDeck.incoming L (KSDeck.slots k) i) (KSDeck.ambient L (KSDeck.slots k) p))
          (b X m z k false p i)) n s := by
  intro k T Q
  let S := ambient L (admissible k) p
  exact viaAmbient (dual Q) (dual S) (dual T) m z n s (b:=true)
    (reverseMap S Q m z (x:=(KSPaths.middle X i j p).2) (middleC X m z i j p))
    (reverseMap T S m z (x:=(KSPaths.middle X i j p).1) (middleB X m z i j p))

theorem backC (p i : Bool) :
    sourceMap (R:=ℂ) (read (dual (ambient L (admissible 5) p)) m z (oppositeC X p i) n s) =
      full (KSDg.first (R:=ℂ) (!i)) fromOne (d X m z i)
        (convert (transpose (KSDeck.ambient L (KSDeck.slots 5) p) (KSDeck.outgoing L (KSDeck.slots 5) i))
          (c X m z 5 i p i)) n s := by
  let T := ambient L (admissible 5) p
  let S := outgoing L (admissible 5) i
  have x := reverseScalar S m z (x:=(closing X p i).2) (closingD X m z p i)
  have y := reverseMap T S m z (x:=(closing X p i).1) (closingC X m z p i)
  cases i
  · exact fromDouble (dual S) (dual T) m z n s (b:=true) x y
  exact fromDouble (dual S) (dual T) m z n s (b:=false) x y

end
end KSUnroll