import KSFullUnrollOpposite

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


open KSTurn (transpose)

def left :=
  (∀ p i, sourceMap (R:=ℂ) (read (ambient L (admissible 4) p) m z (pathA X p i) n s) =
      full (KSDg.first (R:=ℂ) (!i)) fromOne (a X m z i)
        (b X m z 4 (!(!i)) p i) n s) ∧
  (∀ i j p, let k := Reflection.which i j
    middleMap (read (KSPlane.between L (admissible k) i j) m z (pathB X i j p) n s) =
      full fromOne intoOne (b X m z k false p i) (c X m z k true p j) n s) ∧
  (∀ p i, targetMap (read (KSPlane.pairing L (admissible 5) p) m z (pathC X p i) n s) =
      full intoOne (KSDg.last i) (c X m z 5 i p i) (d X m z i) n s)

theorem leftVerified : left X m z n s :=
  ⟨twoA X m z n s,twoB X m z n s,twoC X m z n s⟩

def right :=
  (∀ p i, targetMap (read (dual (dual (ambient L (admissible 4) p))) m z (oppositeA X p i) n s) =
      full intoOne (KSDg.last i)
        (convert (transpose (KSDeck.incoming L (slots 4) i) (KSDeck.ambient L (slots 4) p))
          (b X m z 4 (!(!i)) p i))
        (convert (KSTurn.evaluation (KSDeck.incoming L (slots 4) i)) (a X m z i)) n s) ∧
  (∀ i j p, let k := Reflection.which i j
    let T := incoming L (admissible k) i
    let Q := outgoing L (admissible k) j
    middleMap (invert (read ((dual Q).hom (dual T)) m z (oppositeB X i j p) n s)) =
      full fromOne intoOne
        (convert (transpose (KSDeck.ambient L (slots k) p) (KSDeck.outgoing L (slots k) j))
          (c X m z k true p j))
        (convert (transpose (KSDeck.incoming L (slots k) i) (KSDeck.ambient L (slots k) p))
          (b X m z k false p i)) n s) ∧
  (∀ p i, sourceMap (R:=ℂ) (read (dual (ambient L (admissible 5) p)) m z (oppositeC X p i) n s) =
      full (KSDg.first (R:=ℂ) (!i)) fromOne (d X m z i)
        (convert (transpose (KSDeck.ambient L (slots 5) p) (KSDeck.outgoing L (slots 5) i))
          (c X m z 5 i p i)) n s)

theorem rightVerified : right X m z n s :=
  ⟨backA X m z n s,backB X m z n s,backC X m z n s⟩

end
end KSUnroll