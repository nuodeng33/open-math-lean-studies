import KSFullPathsLegs

namespace KSPaths
open KSSheet
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (admissible)
open KSSingle (Twelve entering leaving)
open KSArrow (slotAt firstEdge lastEdge firstMixed lastMixed)
open KSLocal (Reflection)
variable {L : KSSeed.LatticeMap} (X : Twelve L)

theorem observedIn (s : Fin 6) (b p i : Bool) (h : slotAt s b = KSCov.first i) :
    tracks (entering L 4 p i) (entering L s p i) s 4 b i
      (X.enter p i) (enter X s b p i h) :=
  tracked (entering L 4 p i) (entering L s p i) s 4 b i (h.trans (firstEdge i).symm)
    (fullEntering L s 4 p i) (KSSingle.enterAt L 4 p i i (firstEdge i))
    (KSSingle.enterRestrict L s 4 p i) (X.enter p i)

theorem observedOut (s : Fin 6) (b p i : Bool) (h : slotAt s b = KSCov.lastAt i) :
    tracks (leaving L 5 p i) (leaving L s p i) s 5 b i
      (X.leave p i) (leave X s b p i h) :=
  tracked (leaving L 5 p i) (leaving L s p i) s 5 b i (h.trans (lastEdge i).symm)
    (fullLeaving L s 5 p i) (KSSingle.leaveAt L 5 p i i (lastEdge i))
    (KSSingle.leaveRestrict L s 5 p i) (X.leave p i)

theorem observedStart (i : Bool) :
    let U := KSPlane.incoming L (admissible 4) i
    tracks U U 4 4 (!i) (!i) (X.fromR i) (fromR X i) := by
  intro U
  exact tracked U U 4 4 (!i) (!i) rfl (matchSelf U 4)
    (KSSingle.fromAt L i) (fun z => by rw [KSSingle.self]) (X.fromR i)

theorem observedEnd (i : Bool) :
    let U := KSSingle.closing L i
    tracks U U 5 5 (!i) (!i) (X.toR i) (toR X i) := by
  intro U
  exact tracked U U 5 5 (!i) (!i) rfl (matchSelf U 5)
    (KSSingle.toAt L i) (fun z => by rw [KSSingle.self]) (X.toR i)

end
end KSPaths