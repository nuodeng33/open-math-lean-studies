import KSFullArrowMixed

namespace KSArrow
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSLocal
open KSDeck (Γ V Slot PairFibre FourFibre slots reversing compare reversal gauge step)
variable (L : LatticeMap)
open KSUnary (Arrow Coef pair realizes ProductRule)

def startRule (p i : Bool) :=
  KSUnary.applyRule (KSDeck.incoming L (slots 4) i) (KSDeck.ambient L (slots 4) p)

def endRule (p i : Bool) :=
  KSUnary.composeRule (KSDeck.ambient L (slots 5) p) (KSDeck.outgoing L (slots 5) i)
     KSDeck.System.constant

abbrev Opening (p i : Bool) := Start L i × In L 4 p i (!(!i))
abbrev Closing (p i : Bool) := Out L 5 p i i × Finish L i

theorem first (p i : Bool) : Nonempty (Opening L p i) := by
  have e : slotAt 4 (!(!i)) = KSCov.first i := by rw [Bool.not_not,firstEdge]
  exact ⟨⟨(fromLift L i).some,(inLift L _ p i _ e).some⟩⟩

theorem last (p i : Bool) : Nonempty (Closing L p i) :=
  ⟨⟨(outLift L _ p i i (lastEdge i)).some,(toLift L i).some⟩⟩

def initial (p i : Bool) (x : Opening L p i) :=
  (startRule L p i).multiply (!i) x.1.val x.2.val

def final (p i : Bool) (x : Closing L p i) :=
  (endRule L p i).multiply i x.1.val x.2.val

def enters (p i : Bool) (x : Opening L p i) :=
  (pair (KSDeck.incoming L (slots 4) i).data (!i)).nonzero x.1.val.a ∧
  (pair (before L 4 p i).data (!(!i))).nonzero x.2.val.a ∧
  (KSPlane.ambient L (KSPlane.admissible 4) p).actual
    (KSDeck.source L (slots 4) p i) (initial L p i x)

def exits (p i : Bool) (x : Closing L p i) :=
  (pair (after L 5 p i).data i).nonzero x.1.val.a ∧
  (pair (terminal L i).data (!i)).nonzero x.2.val.a ∧
  (KSPlane.pairing L (KSPlane.admissible 5) p).actual
    (KSDeck.target L (slots 5) p i) (final L p i x)

theorem firstFull (p i : Bool) (x : Opening L p i) : enters L p i x :=
  successful (KSPlane.ambient L (KSPlane.admissible 4) p)
    (startRule L p i) x.1 x.2 (firstPresent L p i)

theorem lastFull (p i : Bool) (x : Closing L p i) : exits L p i x :=
  successful (KSPlane.pairing L (KSPlane.admissible 5) p)
    (endRule L p i) x.1 x.2 (lastPresent L p i)

theorem early (p : Bool) (x : Opening L p false) (y : Opening L p true) :
    (KSPlane.nerve (KSDeck.ambient L (slots 4) p).data).cech.EqualNonzero
      (initial L p false x) (initial L p true y) :=
  (((KSPlane.allEight L).2.1 p).2.2.2 _ _ (firstFull _ _ _ x).2.2 (firstFull _ _ _ y).2.2)

theorem late (p : Bool) (x : Closing L p false) (y : Closing L p true) :
    (KSPlane.nerve (KSDeck.pairing L (slots 5) p).data).cech.EqualNonzero
      (final L p false x) (final L p true y) :=
  (((KSPlane.allEight L).2.2 p).2.2.2 _ _ (lastFull _ _ _ x).2.2 (lastFull _ _ _ y).2.2)

end
end KSArrow