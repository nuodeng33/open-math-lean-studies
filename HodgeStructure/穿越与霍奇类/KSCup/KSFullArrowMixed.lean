import KSFullArrowProduct

namespace KSArrow
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSLocal
open KSDeck (Γ V Slot PairFibre FourFibre slots reversing compare reversal gauge step)
variable (L : LatticeMap)
open KSUnary (Arrow Coef pair realizes ProductRule)

def innerRule (i j p : Bool) :=
  let v := slots (Reflection.which i j)
  KSUnary.composeRule (KSDeck.incoming L v i) (KSDeck.ambient L v p)
    (KSDeck.outgoing L v j)

abbrev Middle (i j p : Bool) :=
  let k := Reflection.which i j
  In L k p i false × Out L k p j true

theorem centre (i j p : Bool) : Nonempty (Middle L i j p) :=
  ⟨⟨(inLift L _ p i false (firstMixed _ _)).some,
    (outLift L _ p j true (lastMixed _ _)).some⟩⟩

def middle (i j p : Bool) (x : Middle L i j p) :=
  (innerRule L i j p).multiply false x.1.val x.2.val

def bright (i j p : Bool) (x : Middle L i j p) :=
  let k := Reflection.which i j
  (pair (before L k p i).data false).nonzero x.1.val.a ∧
  (pair (after L k p j).data true).nonzero x.2.val.a ∧
  (KSPlane.between L (KSPlane.admissible k) i j).actual
    (KSDeck.via L (slots k) p i j) (middle L i j p x)

theorem middleFull (i j p : Bool) (x : Middle L i j p) : bright L i j p x :=
  successful (KSPlane.between L (KSPlane.admissible (Reflection.which i j)) i j)
    (innerRule L i j p) x.1 x.2 (leftPresent L i j p)

theorem meet (i j : Bool) (x : Middle L i j false) (y : Middle L i j true) :
    (KSPlane.nerve (KSDeck.between L (slots (Reflection.which i j)) i j).data).cech.EqualNonzero
      (middle L i j false x) (middle L i j true y) :=
  (((KSPlane.allEight L).1 i j).2.2.2 _ _ (middleFull _ _ _ _ x).2.2
    (middleFull _ _ _ _ y).2.2)

end
end KSArrow