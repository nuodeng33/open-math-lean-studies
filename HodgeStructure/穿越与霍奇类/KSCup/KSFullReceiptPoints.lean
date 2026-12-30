import KSFullReceiptCenters

namespace KSReceipt
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ V slots)
open KSPlane (Lift admissible)
open KSReframe (slot correction display canonical)
open KSLocal (Reflection)
open KSSeed
variable {L : LatticeMap} (s : KSSingle.Twelve L) (z : V)

def entrance (p : Bool) :=
  evaluate (KSPlane.ambient L (admissible 4) p) z
    (KSCov.full (correction L) (slot 4 z) p)
    ((canonical L).source (display 4 z) p false) ((canonical L).source (display 4 z) p true)
    (KSArrow.initial L p false (s.opening p false))
    (KSArrow.initial L p true (s.opening p true))

def exit (p : Bool) :=
  evaluate (KSPlane.pairing L (admissible 5) p) z
    (KSCov.target (correction L) (slot 5 z) p)
    ((canonical L).target (display 5 z) p false) ((canonical L).target (display 5 z) p true)
    (KSArrow.final L p false (s.closing p false))
    (KSArrow.final L p true (s.closing p true))

def between (i j : Bool) :=
  let k := Reflection.which i j
  evaluate (KSPlane.between L (admissible k) i j) z
    (KSCov.middle (correction L) (slot k z) i j)
    ((canonical L).via (display k z) false i j) ((canonical L).via (display k z) true i j)
    (KSArrow.middle L i j false (s.middle i j false))
    (KSArrow.middle L i j true (s.middle i j true))

theorem entering (h : KSDeck.plane z) (p : Bool) : entrance s z p :=
  centers _ z h _
    (KSReframe.first L p false h) (KSReframe.first L p true h)
    (KSDeck.sourceEq L p z h) ((KSDeck.reversing L z).unitSource _ p 0)
    (s.every.2.1.2.1 p false).2.2 (s.every.2.1.2.1 p true).2.2
    (s.every.2.2.2.1 p)

theorem leaving (h : KSDeck.plane z) (p : Bool) : exit s z p :=
  centers _ z h _
    (KSReframe.final L p false h) (KSReframe.final L p true h)
    (KSDeck.targetEq L p z h) (KSReframe.finalLive L p z)
    (s.every.2.1.2.2 p false).2.2 (s.every.2.1.2.2 p true).2.2
    (s.every.2.2.2.2 p)

theorem passing (h : KSDeck.plane z) (i j : Bool) : between s z i j :=
  centers _ z h _
    (KSReframe.mixed L false i j h) (KSReframe.mixed L true i j h)
    (KSDeck.viaEq L i j z h) (KSReframe.mixedLive L i j z h)
    (s.every.2.1.1 i j false).2.2 (s.every.2.1.1 i j true).2.2
    (s.every.2.2.1 i j)

end
end KSReceipt