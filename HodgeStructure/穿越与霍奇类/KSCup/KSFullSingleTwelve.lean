import KSFullSingleGate

namespace KSSingle
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ Lift)
open KSDeck (Γ Sec V Slot Data input slots)
open KSSeed
open KSLocal (Reflection)
open KSUnary (Arrow Action)
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable [FiniteDimensional ℂ A]
open KSArrow (slotAt)
open KSPlane (admissible)
variable (L : LatticeMap)

abbrev Twelve :=
    (∀ i : Bool, Lifted (!i) (KSPlane.incoming L (admissible 4) i) (KSArrow.start L i)) ×
    (∀ p i : Bool, Lifted i (entering L 4 p i) (KSArrow.enter L 4 p i)) ×
    (∀ p i : Bool, Lifted i (leaving L 5 p i) (KSArrow.leave L 5 p i)) ×
    (∀ i : Bool, Lifted (!i) (closing L i) KSArrow.finish)

namespace Twelve
variable {L : LatticeMap} (s : Twelve L)
def fromR := s.1
def enter := s.2.1
def leave := s.2.2.1
def toR := s.2.2.2
end Twelve

set_option maxHeartbeats 900000 in
theorem existsTwelve : Nonempty (Twelve L) := by
  have q (i : Bool) := available (!i) (KSPlane.incoming L (admissible 4) i)
    (KSArrow.start L i) (KSDeck.starting L _ _) (fromAt L i)
  have u (p i : Bool) := available i (entering L 4 p i) (KSArrow.enter L 4 p i)
    (KSDeck.operator _ fun x => KSDeck.entering _ _ _ _ (KSDeck.const x))
    (enterAt L _ p i i (KSArrow.firstEdge i))
  have v (p i : Bool) := available i (leaving L 5 p i) (KSArrow.leave L 5 p i)
    (KSDeck.operator _ fun x => KSDeck.leaving _ _ _ _ (KSDeck.const x))
    (leaveAt L _ p i i (KSArrow.lastEdge i))
  have t (i : Bool) := available (!i) (closing L i)
    KSArrow.finish (KSDeck.const _) (toAt L i)
  exact ⟨⟨fun i => (q i).some,fun p i => (u p i).some,
      fun p i => (v p i).some,fun i => (t i).some⟩⟩

end
end KSSingle