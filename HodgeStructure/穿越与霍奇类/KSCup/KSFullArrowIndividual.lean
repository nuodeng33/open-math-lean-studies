import KSFullArrowEnds

namespace KSArrow
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSLocal
open KSDeck (Γ V Slot PairFibre FourFibre slots reversing compare reversal gauge step)
variable (L : LatticeMap)

def checked :=
  (∀ i j p, Nonempty (Middle L i j p) ∧ ∀ x, bright L i j p x) ∧
  (∀ p i, Nonempty (Opening L p i) ∧ ∀ x, enters L p i x) ∧
  (∀ p i, Nonempty (Closing L p i) ∧ ∀ x, exits L p i x) ∧
  (∀ i j x y,
    (KSPlane.nerve (KSDeck.between L (slots (Reflection.which i j)) i j).data).cech.EqualNonzero
      (middle L i j false x) (middle L i j true y)) ∧
  (∀ p x y, (KSPlane.nerve (KSDeck.ambient L (slots 4) p).data).cech.EqualNonzero
    (initial L p false x) (initial L p true y)) ∧
  (∀ p x y, (KSPlane.nerve (KSDeck.pairing L (slots 5) p).data).cech.EqualNonzero
    (final L p false x) (final L p true y))

theorem individual : checked L :=
  ⟨fun i j p => ⟨centre L i j p,middleFull L i j p⟩,
   fun p i => ⟨first L p i,firstFull L p i⟩,
   fun p i => ⟨last L p i,lastFull L p i⟩,meet L,early L,late L⟩

end
end KSArrow