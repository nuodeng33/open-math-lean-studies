import KSFullCobZero

namespace KSCob
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ Lift)
open KSSeed
open KSDeck (Γ V Sec)
open KSUnary (Arrow)
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable [FiniteDimensional ℂ A]
variable {U : KSDeck.System A} {T : Lift U} {b : Bool} {F : V → A}

theorem same (x y : KSSingle.Lifted b T F) : null (subtract x.val y.val) := by
  apply (exactness _).mpr
  have c : KSKoszul.ideal (KSUnary.equations b) (x.val.a - y.val.a) := by
    apply (KSUnary.sectionIdeal _ _).mpr
    intro z h
    change x.val.a.val z - y.val.a.val z = 0
    rw [x.property z h,y.property z h,sub_self]
  obtain ⟨p,q,e⟩ := c
  exact ⟨p,q,e.symm⟩

theorem uniqueness (v w : KSArrow.Realization U b F) :
    null (subtract v.val w.val) := by
  apply (exactness _).mpr
  have c : KSKoszul.ideal (KSUnary.equations b) (v.val.a - w.val.a) := by
    apply (KSUnary.fullIdeal _ _).mpr
    intro m z h
    change (v.val.a m).val z - (w.val.a m).val z = 0
    rw [v.property m z h,w.property m z h,sub_self]
  obtain ⟨p,q,e⟩ := c
  exact ⟨p,q,e.symm⟩

variable {L : LatticeMap}

def differsByBoundary (s t : KSSingle.Twelve L) :=
  (∀ i, null (subtract (s.fromR i).val (t.fromR i).val)) ∧
  (∀ p i, null (subtract (s.enter p i).val (t.enter p i).val)) ∧
  (∀ p i, null (subtract (s.leave p i).val (t.leave p i).val)) ∧
  (∀ i, null (subtract (s.toR i).val (t.toR i).val))

def survives (s : KSSingle.Twelve L) :=
  (∀ i, ¬null (s.fromR i).val) ∧ (∀ p i, ¬null (s.enter p i).val) ∧
  (∀ p i, ¬null (s.leave p i).val) ∧ (∀ i, ¬null (s.toR i).val)

theorem congruent (s t : KSSingle.Twelve L) : differsByBoundary s t :=
  ⟨fun i => same (s.fromR i) _,fun p i => same (s.enter p i) _,
   fun p i => same (s.leave p i) _,fun i => same (s.toR i) _⟩

theorem nonzero (s : KSSingle.Twelve L) : survives s :=
  ⟨fun i => (detected _).mpr (s.before false i).1,
   fun p i => (detected _).mpr (s.before p i).2,
   fun p i => (detected _).mpr (s.after p i).1,
   fun i => (detected _).mpr (s.after false i).2⟩

end
end KSCob