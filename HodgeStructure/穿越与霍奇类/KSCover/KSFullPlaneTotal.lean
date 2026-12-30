import KSFullPlaneActions

namespace KSPlane
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSKoszul
open KSDeck (Γ V I Sec Data plane downstairs)
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable [FiniteDimensional ℂ A]
variable (T : Data A)

theorem upD (x : (downstairs A).Total) :
    up (T.nerve.cech.D x) = (nerve T).cech.D (up x) := by
  change up ((fun p => (downstairs A).vertical p (x p)) + T.nerve.delta x) =
    (fun p => (grid A).vertical p (up x p)) + (nerve T).delta (up x)
  rw [map_add,upDelta]
  rfl

theorem downD (x : (grid A).Total) :
    down ((nerve T).cech.D x) = T.nerve.cech.D (down x) := by
  change down ((fun p => (grid A).vertical p (x p)) + (nerve T).delta x) =
    (fun p => (downstairs A).vertical p (down x p)) + T.nerve.delta (down x)
  rw [map_add,downDelta]
  rfl

theorem upHom {n : ℕ} {x : (downstairs A).Total} (h : (downstairs A).hom n x) :
    (grid A).hom n (up x) := fun p i j k e => h p (short i.2) j k e

theorem downHom {n : ℕ} {x : (grid A).Total} (h : (grid A).hom n x) :
    (downstairs A).hom n (down x) := fun p i j k e => h p (0,long i) j k e

theorem upCycle {x : (downstairs A).Total} (h : T.nerve.cech.Cycle x) :
    (nerve T).cech.Cycle (up x) := ⟨upHom h.1,by rw [←upD,h.2,map_zero]⟩

theorem downCycle {x : (grid A).Total} (h : (nerve T).cech.Cycle x) :
    T.nerve.cech.Cycle (down x) := ⟨downHom h.1,by rw [←downD,h.2,map_zero]⟩

theorem upZero {x : (downstairs A).Total} :
    (nerve T).cech.ZeroClass (up x) ↔ T.nerve.cech.ZeroClass x := by
  constructor
  · rintro ⟨u,s,e⟩
    exact ⟨down u,downHom s,by rw [←downD,e,retract]⟩
  rintro ⟨u,s,rfl⟩
  exact ⟨up u,upHom s,(upD _ _).symm⟩

theorem upNonzero {x y : (downstairs A).Total}
    (h : T.nerve.cech.EqualNonzero x y) :
    (nerve T).cech.EqualNonzero (up x) (up y) :=
  ⟨by rw [←map_sub,upZero];exact h.1,
    fun a => h.2.1 ((upZero _).mp a),fun a => h.2.2 ((upZero _).mp a)⟩

end
end KSPlane