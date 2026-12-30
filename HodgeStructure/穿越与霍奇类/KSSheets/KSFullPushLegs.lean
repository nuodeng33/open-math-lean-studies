import KSFullPushDual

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

def a (i : Bool) := single (incoming L (admissible 4) i) m z 4 4 (!i) (!i) (X.fromR i)
def b (s : Fin 6) (r p i : Bool) :=
  single (KSSingle.entering L 4 p i) m z s 4 r i (X.enter p i)
def c (s : Fin 6) (r p i : Bool) :=
  single (KSSingle.leaving L 5 p i) m z s 5 r i (X.leave p i)
def d (i : Bool) := single (KSSingle.closing L i) m z 5 5 (!i) (!i) (X.toR i)

theorem openingA (p i : Bool) :
    carries (incoming L (admissible 4) i) m z (opening X p i).1.val (a X m z i) :=
  onSingle _ m z _ (KSPaths.first X p i).1

theorem openingB (p i : Bool) :
    carries (KSSingle.entering L 4 p i) m z (opening X p i).2.val (b X m z 4 (!(!i)) p i) :=
  onSingle _ m z _ (KSPaths.first X p i).2

theorem middleB (i j p : Bool) :
    let k := Reflection.which i j
    carries (KSSingle.entering L k p i) m z (KSPaths.middle X i j p).1.val
      (b X m z k false p i) :=
  onSingle _ m z _ (KSPaths.via X i j p).1

theorem middleC (i j p : Bool) :
    let k := Reflection.which i j
    carries (KSSingle.leaving L k p j) m z (KSPaths.middle X i j p).2.val
      (c X m z k true p j) :=
  onSingle _ m z _ (KSPaths.via X i j p).2

theorem closingC (p i : Bool) :
    carries (KSSingle.leaving L 5 p i) m z (closing X p i).1.val (c X m z 5 i p i) :=
  onSingle _ m z _ (KSPaths.last X p i).1

theorem closingD (p i : Bool) :
    carries (KSSingle.closing L i) m z (closing X p i).2.val (d X m z i) :=
  onSingle _ m z _ (KSPaths.last X p i).2

end
end KSPush