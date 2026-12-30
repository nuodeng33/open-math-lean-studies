import KSFullReframeRead

namespace KSReframe
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSLocal
open KSDeck (Key Slot V Γ PairFibre FourFibre)
variable (L : LatticeMap)

def display (k : Fin 6) (z : V) := KSPatch.tuple (KSDeck.planeMap k z)

theorem coevaluation (p i : Bool) {z : V} (h : normal i z) (x : PairFibre) :
    KSCov.full (correction L) (slot 4 z) p ((seed L).enter (slot 4 z) p i x) =
      (canonical L).enter (display 4 z) p i
       (KSCov.entry (correction L) (slot 4 z) i x) := by
  rw [KSCov.enters _ _ _ _ _ (firstAt h),replaced,enters,onBase,display]

theorem evaluation (p i : Bool) {z : V} (h : normal i z) (x : FourFibre) :
    KSCov.exit (correction L) (slot 5 z) i ((seed L).leave (slot 5 z) p i x) =
      (canonical L).leave (display 5 z) p i
       (KSCov.full (correction L) (slot 5 z) p x) := by
  rw [KSCov.leaves _ _ _ _ _ (lastAt h),replaced,leaves,onBase,display]

theorem initial (i : Bool) {z : V} (h : KSDeck.plane z) (x : ℂ) :
    KSCov.entry (correction L) (slot 4 z) i ((seed L).start (slot 4 z) i x) =
      (canonical L).start (display 4 z) i x := by
  rw [KSCov.starts _ _ _ (crossing 4 h),replaced,starts,onBase,display]

theorem last (i : Bool) {z : V} (h : KSDeck.plane z) (x : PairFibre) :
    KSKoszul.evaluation (KSCov.exit (correction L) (slot 5 z) i x) =
      KSKoszul.evaluation x :=
  KSCov.ends _ _ (crossing 5 h) _ _

theorem mixed (p i j : Bool) {z : V} (h : KSDeck.plane z) :
    let k := Reflection.which i j
    KSCov.middle (correction L) (slot k z) i j (KSDeck.via L (KSDeck.slots k) p i j z) =
      (canonical L).via (display k z) p i j := by
  intro k
  have e := KSCov.via (seed L) (correction L) _ p i j (crossing k h)
  rw [replaced,via,onBase] at e
  cases p <;> cases i <;> cases j <;> exact e

theorem first (p i : Bool) {z : V} (h : KSDeck.plane z) :
    KSCov.full (correction L) (slot 4 z) p (KSDeck.source L (KSDeck.slots 4) p i z) =
      (canonical L).source (display 4 z) p i := by
  have e := KSCov.source (seed L) (correction L) _ p i (crossing 4 h)
  rw [replaced,launch,onBase] at e
  cases p <;> cases i <;> exact e

theorem final (p i : Bool) {z : V} (h : KSDeck.plane z) :
    KSCov.target (correction L) (slot 5 z) p (KSDeck.target L (KSDeck.slots 5) p i z) =
      (canonical L).target (display 5 z) p i := by
  have e := KSCov.out (seed L) (correction L) _ p i (crossing 5 h)
  rw [replaced,arrive,onBase] at e
  cases p <;> cases i <;> exact e

end
end KSReframe