import KSFullJoinTurn

namespace KSJoin
open KSUnary KSKoszul KSSplice
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (admissible incoming outgoing ambient)
open KSDeck (Γ V slots)
open KSLocal (Reflection)
open KSPaths (pathA pathB pathC oppositeA oppositeB oppositeC)
open KSPush (a b c d dual convert)
open KSInflate (read)
open KSSingle (coords)
variable {L : KSSeed.LatticeMap} (X : KSSingle.Twelve L) (m : Γ) (z : V)

theorem first (i : Bool) : KSShift.source (coords (!i) z) (a X m z i) :=
  KSShift.physical (incoming L (admissible 4) i) 4 4 (!i) (!i) rfl (X.fromR i) m z

theorem enter (s : Fin 6) (e p i : Bool)
    (h : KSArrow.slotAt s e = KSCov.first i) :
    KSShift.source (coords e z) (b X m z s e p i) :=
  KSShift.physical (KSSingle.entering L 4 p i) s 4 e i
    (h.trans (KSArrow.firstEdge i).symm) (X.enter p i) m z

theorem leave (s : Fin 6) (e p i : Bool)
    (h : KSArrow.slotAt s e = KSCov.lastAt i) :
    KSShift.source (coords e z) (c X m z s e p i) :=
  KSShift.physical (KSSingle.leaving L 5 p i) s 5 e i
    (h.trans (KSArrow.lastEdge i).symm) (X.leave p i) m z

theorem last (i : Bool) : KSShift.source (coords (!i) z) (d X m z i) :=
  KSShift.physical (KSSingle.closing L i) 5 5 (!i) (!i) rfl (X.toR i) m z

end
end KSJoin