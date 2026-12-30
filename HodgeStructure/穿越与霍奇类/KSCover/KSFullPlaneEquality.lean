import KSFullPlaneReturn

namespace KSPlane
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSKoszul
open KSDeck (Γ V I Sec Data plane downstairs)
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable [FiniteDimensional ℂ A]
variable (T : Data A)

def displays (F : V → A) (x : (grid A).Total) : Prop :=
  (nerve T).cech.Cycle x ∧ ∀ m : Γ, KSDeck.Data.along (x 0 (m,base) 3 3 : Sec A).val F

def exhibits (F H : V → A) :=
  (∃ x, displays T F x) ∧ (∃ y, displays T H y) ∧
    ∀ x y, displays T F x → displays T H y → (nerve T).cech.EqualNonzero x y

theorem displaysUp {F : V → A} {x : (downstairs A).Total} (h : T.witnesses F x) :
    displays T F (up x) := ⟨upCycle T h.1,fun _ => h.2⟩

theorem displaysDown {F : V → A} {x : (grid A).Total} (h : displays T F x) :
    T.witnesses F (down x) := by
  refine ⟨downCycle T h.1,?_⟩
  have q : long KSDeck.base = base := cellZero _
  change KSDeck.Data.along (x 0 (0,long KSDeck.base) 3 3 : Sec A).val F
  rw [q]
  exact h.2 _

theorem detected {F : V → A} {x : (grid A).Total}
    (h : (nerve T).cech.Cycle x) : displays T F x ↔ T.witnesses F (down x) := by
  refine ⟨displaysDown T,fun u => ⟨h,?_⟩⟩
  intro m z p
  have e := u.2 z p
  change (x 0 (0,long KSDeck.base) 3 3 : Sec A).val z = F z at e
  rw [cellZero (long KSDeck.base)] at e
  exact (sampled T h m z p).trans e

theorem compare {F H : V → A} (u : KSDeck.exhibits T F H) :
    exhibits T F H := by
  obtain ⟨x,y,t,s,_⟩ := u.2
  refine ⟨⟨_,displaysUp T t⟩,⟨_,displaysUp T s⟩,?_⟩
  intro a b ha hb
  obtain ⟨h,k,l⟩ := u.1.2.2.2.2 _ _ (displaysDown _ ha) (displaysDown _ hb)
  exact ⟨(downSame T ha.1 hb.1).mp h,fun e => k ((downZero T ha.1).mpr e),
    fun e => l ((downZero T hb.1).mpr e)⟩

end
end KSPlane