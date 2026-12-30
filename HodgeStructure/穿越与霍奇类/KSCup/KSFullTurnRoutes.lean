import KSFullTurnModels

namespace KSTurn
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ V slots)
open KSLocal (Reflection)
open KSSeed (LatticeMap)
open KSPlane (grid nerve displays)
variable {L : LatticeMap} (s : KSSingle.Twelve L)

def first (p i : Bool) :=
  let X := s.opening p i
  (reverseStart (KSDeck.incoming L (slots 4) i) (KSDeck.ambient L (slots 4) p)).reversed
    (!i) X.1 X.2

def middle (p i j : Bool) :=
  let k := Reflection.which i j
  let X := s.middle i j p
  (reverseMiddle (KSDeck.incoming L (slots k) i) (KSDeck.ambient L (slots k) p)
    (KSDeck.outgoing L (slots k) j)).reversed false X.1 X.2

def final (p i : Bool) :=
  let X := s.closing p i
  (reverseEnd (KSDeck.ambient L (slots 5) p) (KSDeck.outgoing L (slots 5) i)).reversed
    i X.1 X.2

theorem start (p i : Bool) :
    displays (dual (dual (KSDeck.ambient L (slots 4) p))).data
      (fun z => Module.Dual.eval ℂ _ (KSDeck.source L (slots 4) p i z))
      (first s p i) :=
  (reverseStart (KSDeck.incoming L (slots 4) i)
      (KSDeck.ambient L (slots 4) p)).reverseActual (!i) (s.opening p i).1 (s.opening p i).2

theorem between (p i j : Bool) :
    let k := Reflection.which i j
    displays ((dual (KSDeck.outgoing L (slots k) j)).hom
        (dual (KSDeck.incoming L (slots k) i))).data
      (fun z => Module.Dual.transpose (KSDeck.via L (slots k) p i j z))
      (middle s p i j) :=
  let k := Reflection.which i j
  (reverseMiddle (KSDeck.incoming L (slots k) i) (KSDeck.ambient L (slots k) p)
      (KSDeck.outgoing L (slots k) j)).reverseActual false (s.middle i j p).1 (s.middle i j p).2

theorem finish (p i : Bool) :
    displays (dual (KSDeck.ambient L (slots 5) p)).data
      (KSDeck.target L (slots 5) p i) (final s p i) :=
  (reverseEnd (KSDeck.ambient L (slots 5) p) (KSDeck.outgoing L (slots 5) i)).reverseActual
    i (s.closing p i).1 (s.closing p i).2

end
end KSTurn