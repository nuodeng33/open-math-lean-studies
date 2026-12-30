import KSFullPathsPlain

namespace KSPaths
open KSSheet
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (admissible)
open KSSingle (Twelve entering leaving)
open KSArrow (slotAt firstEdge lastEdge firstMixed lastMixed)
open KSLocal (Reflection)
variable {L : KSSeed.LatticeMap} (X : Twelve L)

open KSDeck (slots incoming outgoing ambient)
open KSPlane (displays)
open KSTurn (reverseStart reverseMiddle reverseEnd dual)

def oppositeA (p i : Bool) :=
  (reverseStart (incoming L (slots 4) i) (ambient L (slots 4) p)).reversed
    (!i) (opening X p i).1 (opening X p i).2

def oppositeB (i j p : Bool) :=
  let v := slots (Reflection.which i j)
  (reverseMiddle (incoming L v i) (ambient L v p) (outgoing L v j)).reversed
    false (middle X i j p).1 (middle X i j p).2

def oppositeC (p i : Bool) :=
  (reverseEnd (ambient L (slots 5) p) (outgoing L (slots 5) i)).reversed
    i (closing X p i).1 (closing X p i).2

theorem readA (p i : Bool) :
    displays (dual (dual (ambient L (slots 4) p))).data
      (fun z => Module.Dual.eval ℂ _ (KSDeck.source L (slots 4) p i z))
      (oppositeA X p i) :=
  (reverseStart (incoming L (slots 4) i) (ambient L (slots 4) p)).reverseActual
    (!i) (opening X p i).1 (opening X p i).2

theorem readB (i j p : Bool) :
    let v := slots (Reflection.which i j)
    displays ((dual (outgoing L v j)).hom (dual (incoming L v i))).data
      (fun z => Module.Dual.transpose (KSDeck.via L v p i j z))
      (oppositeB X i j p) :=
  let v := slots (Reflection.which i j)
  (reverseMiddle (incoming L v i) (ambient L v p) (outgoing L v j)).reverseActual
    false (middle X i j p).1 (middle X i j p).2

theorem readC (p i : Bool) :
    displays (dual (ambient L (slots 5) p)).data
      (KSDeck.target L (slots 5) p i) (oppositeC X p i) :=
  (reverseEnd (ambient L (slots 5) p) (outgoing L (slots 5) i)).reverseActual
    i (closing X p i).1 (closing X p i).2

end
end KSPaths