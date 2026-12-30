import KSFullNetworkDiagram

namespace KSNetwork
open KSTranslate
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ PairFibre FourFibre)
open KSSeed (LatticeMap)
open KSPlane (admissible ambient)
open KSSpine (positive negative PB PM)
open KSPush (dual)
open KSSingle (move)
variable {L : LatticeMap} (X : KSSingle.Twelve L)

def direct (L : LatticeMap) : Nodes PairFibre FourFibre PairFibre where
  west i := incoming i (KSPlane.incoming L (admissible 4) i)
  center p := middle (ambient L (admissible 4) p)
  east j := rebase 4 5 (outgoing j (KSPlane.outgoing L (admissible 5) j))

def opposite (L : LatticeMap) : Nodes PB PM PB where
  west i := incoming i (dual (KSPlane.outgoing L (admissible 5) i))
  center p := middle (dual (ambient L (admissible 5) p))
  east j := rebase 5 4 (outgoing j (dual (KSPlane.incoming L (admissible 4) j)))

theorem directRegular (L : LatticeMap) : regular 4 5 (direct L) :=
  ⟨sourceValid,fun i => incomingValid i (KSPlane.incoming L (admissible 4) i),
    fun p => middleValid (ambient L (admissible 4) p),
    fun j => baseValid 4 5 (outgoingValid j (KSPlane.outgoing L (admissible 5) j)) (several _ _),
    baseValid 4 5 targetValid (several _ _)⟩

theorem oppositeRegular (L : LatticeMap) : regular 5 4 (opposite L) :=
  ⟨sourceValid,fun i => incomingValid i (dual (KSPlane.outgoing L (admissible 5) i)),
    fun p => middleValid (dual (ambient L (admissible 5) p)),
    fun j => baseValid 5 4 (outgoingValid j (dual (KSPlane.incoming L (admissible 4) j))) (several _ _),
    baseValid 5 4 targetValid (several _ _)⟩

end
end KSNetwork