import KSFullSingleSpecialize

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

namespace Twelve
variable {L : LatticeMap} (s : Twelve L)

def alive :=
  (∀ p i, (system (!i) (KSPlane.incoming L (KSPlane.admissible 4) i)).nonzero
       (s.fromR i).val.a ∧ (system i (entering L 4 p i)).nonzero (s.enter p i).val.a) ∧
  (∀ p i, (system i (leaving L 5 p i)).nonzero (s.leave p i).val.a ∧
     (system (!i) (KSSingle.closing L i)).nonzero (s.toR i).val.a)

def composed :=
  (∀ i j p, KSArrow.bright L i j p (s.middle i j p)) ∧
  (∀ p i, KSArrow.enters L p i (s.opening p i)) ∧
  (∀ p i, KSArrow.exits L p i (s.closing p i))

def cancels :=
  (∀ i j, (KSPlane.nerve (KSDeck.between L (slots (Reflection.which i j)) i j).data).cech.EqualNonzero
    (KSArrow.middle L i j false (s.middle i j false))
    (KSArrow.middle L i j true (s.middle i j true))) ∧
  (∀ p, (KSPlane.nerve (KSDeck.ambient L (slots 4) p).data).cech.EqualNonzero
    (KSArrow.initial L p false (s.opening p false))
    (KSArrow.initial L p true (s.opening p true))) ∧
  (∀ p, (KSPlane.nerve (KSDeck.pairing L (slots 5) p).data).cech.EqualNonzero
    (KSArrow.final L p false (s.closing p false))
    (KSArrow.final L p true (s.closing p true)))

theorem every : s.alive ∧ s.composed ∧ s.cancels :=
  ⟨⟨s.before,s.after⟩,
   ⟨fun i j p => KSArrow.middleFull L i j p _,fun p i => KSArrow.firstFull L p i _,
    fun p i => KSArrow.lastFull L p i _⟩,
   ⟨fun i j => KSArrow.meet L i j _ _,fun p => KSArrow.early L p _ _,
    fun p => KSArrow.late L p _ _⟩⟩

end Twelve

theorem all (L : LatticeMap) :
    ∃ s : Twelve L, s.alive ∧ s.composed ∧ s.cancels := by
  obtain ⟨s⟩ := existsTwelve L
  exact ⟨s,s.every⟩

theorem twoSides :
    ∃ x : (j : Bool) → Twelve (KSSeed.before j),
      ∀ j, (x j).alive ∧ (x j).composed ∧ (x j).cancels := by
  choose x h using fun j => all (KSSeed.before j)
  exact ⟨x,h⟩

end
end KSSingle