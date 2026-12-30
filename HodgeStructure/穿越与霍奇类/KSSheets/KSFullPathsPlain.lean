import KSFullPathsPairs

namespace KSPaths
open KSSheet
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (admissible)
open KSSingle (Twelve entering leaving)
open KSArrow (slotAt firstEdge lastEdge firstMixed lastMixed)
open KSLocal (Reflection)
variable {L : KSSeed.LatticeMap} (X : Twelve L)

open KSDeck (slots)
open KSPlane (nerve)

def pathA (p i : Bool) := KSArrow.initial L p i (opening X p i)
def pathB (i j p : Bool) := KSArrow.middle L i j p (middle X i j p)
def pathC (p i : Bool) := KSArrow.final L p i (closing X p i)

def direct :=
  (∀ p, (nerve (KSDeck.ambient L (slots 4) p).data).cech.EqualNonzero
    (pathA X p false) (pathA X p true)) ∧
  (∀ i j, (nerve (KSDeck.between L (slots (Reflection.which i j)) i j).data).cech.EqualNonzero
    (pathB X i j false) (pathB X i j true)) ∧
  (∀ p, (nerve (KSDeck.pairing L (slots 5) p).data).cech.EqualNonzero
    (pathC X p false) (pathC X p true))

theorem paired : direct X :=
    ⟨fun p => KSArrow.early L p (opening X p false) (opening X p true),
     fun i j => KSArrow.meet L i j (middle X i j false) (middle X i j true),
     fun p => KSArrow.late L p (closing X p false) (closing X p true)⟩

def atPoint :=
  (∀ p i, KSArrow.enters L p i (opening X p i)) ∧
  (∀ i j p, KSArrow.bright L i j p (middle X i j p)) ∧
  (∀ p i, KSArrow.exits L p i (closing X p i))

theorem present : atPoint X :=
  ⟨fun p i => KSArrow.firstFull L p i (opening X p i),fun i j p => KSArrow.middleFull L i j p (middle X i j p),
    fun p i => KSArrow.lastFull L p i (closing X p i)⟩

end
end KSPaths