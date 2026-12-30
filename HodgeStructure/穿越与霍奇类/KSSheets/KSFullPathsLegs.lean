import KSFullSheetRigid

namespace KSPaths
open KSSheet
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (admissible)
open KSSingle (Twelve entering leaving)
open KSArrow (slotAt firstEdge lastEdge firstMixed lastMixed)
open KSLocal (Reflection)
variable {L : KSSeed.LatticeMap} (X : Twelve L)

def enter (s : Fin 6) (b p i : Bool) (h : slotAt s b = KSCov.first i) :
    KSArrow.In L s p i b :=
  readout (entering L 4 p i) (entering L s p i) s 4 b i (h.trans (firstEdge i).symm)
    (fullEntering L s 4 p i) (KSSingle.enterAt L 4 p i i (firstEdge i))
    (KSSingle.enterRestrict L s 4 p i) (X.enter p i)

def leave (s : Fin 6) (b p i : Bool) (h : slotAt s b = KSCov.lastAt i) :
    KSArrow.Out L s p i b :=
  readout (leaving L 5 p i) (leaving L s p i) s 5 b i (h.trans (lastEdge i).symm)
    (fullLeaving L s 5 p i) (KSSingle.leaveAt L 5 p i i (lastEdge i))
    (KSSingle.leaveRestrict L s 5 p i) (X.leave p i)

def fromR (i : Bool) : KSArrow.Start L i :=
  let U := KSPlane.incoming L (admissible 4) i
  readout U U 4 4 (!i) (!i) rfl (matchSelf U 4)
    (KSSingle.fromAt L i) (fun z => by rw [KSSingle.self]) (X.fromR i)

def toR (i : Bool) : KSArrow.Finish L i :=
  let U := KSSingle.closing L i
  readout U U 5 5 (!i) (!i) rfl (matchSelf U 5)
    (KSSingle.toAt L i) (fun z => by rw [KSSingle.self]) (X.toR i)

def opening (p i : Bool) : KSArrow.Opening L p i :=
  ⟨fromR X i,enter X 4 (!(!i)) p i (by rw [Bool.not_not,firstEdge])⟩

def middle (i j p : Bool) : KSArrow.Middle L i j p :=
  ⟨enter X _ false p i (firstMixed i j),leave X _ true p j (lastMixed i j)⟩

def closing (p i : Bool) : KSArrow.Closing L p i :=
  ⟨leave X 5 i p i (lastEdge i),toR X i⟩

end
end KSPaths