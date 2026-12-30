import KSFullDeckNerve

namespace KSDeck
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSKoszul
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable [FiniteDimensional ℂ A]

namespace Data
variable (T : Data A)

def along (u v : V → A) := ∀ x, plane x → u x = v x

def realizes (F : V → A) :=
  ∀ F' : Sec A, along F'.val F → ∃ x, T.nerve.cech.Cycle x ∧ x 0 = leading F'

def witnesses (F : V → A) (x : (downstairs A).Total) :=
  T.nerve.cech.Cycle x ∧ along (x 0 base 3 3 : Sec A).val F

def equal (F H : V → A) :=
    reg F ∧ reg H ∧ T.realizes F ∧ T.realizes H ∧
    ∀ x y, T.witnesses F x → T.witnesses H y → T.nerve.cech.EqualNonzero x y

theorem checkLift (F : Sec A) :
    (∃ x, T.nerve.cech.Cycle x ∧ x 0 = leading F) ↔ T.fixedClass F :=
  (T.nerve.cech.extend (leading F) (fun _ => endSlot (M:=Sec A) F)).trans (T.compatible F)

theorem allCycles (F H : V → A) (eq : along F H) (nz : F 0 ≠ 0)
    (x y : (downstairs A).Total) (p : T.witnesses F x) (q : T.witnesses H y) :
    T.nerve.cech.EqualNonzero x y := by
  apply T.nerve.cech.nonzeroClasses p.1 q.1
  · intro w
    have r : w = base := cellZero w
    subst w
    exact (distinct _ _).mpr fun z h => (p.2 z h).trans ((eq z h).trans (q.2 z h).symm)
  intro m
  exact nz ((p.2 0 planeZero).symm.trans ((onPlane _).mp (m base) 0 planeZero))

theorem fromPlane (F H : V → A) (u : reg F) (v : reg H)
    (eq : along F H) (nz : F 0 ≠ 0)
    (a : ∀ l z, plane z → T.frame l z (F (shift l z)) = F z) :
    T.equal F H := by
  have k (w : Sec A) (s : along w.val F) : T.fixedClass w := by
    intro l z h
    rw [s _ (shiftPlane l z h),a l z h,s _ h]
  refine ⟨u,v,fun w s => (T.checkLift w).mpr (k w s),?_,T.allCycles F H eq nz⟩
  intro w s
  exact (T.checkLift w).mpr (k w fun z h => (s z h).trans (eq z h).symm)

theorem existsPair {F H : V → A} (m : T.equal F H) :
    ∃ x y, T.witnesses F x ∧ T.witnesses H y ∧ T.nerve.cech.EqualNonzero x y := by
  obtain ⟨x,p,e⟩ := m.2.2.1 ⟨F,m.1⟩ (fun _ _ => rfl)
  obtain ⟨y,q,d⟩ := m.2.2.2.1 ⟨H,m.2.1⟩ (fun _ _ => rfl)
  have k : T.witnesses F x := ⟨p,by rw [e];exact fun _ _ => rfl⟩
  have j : T.witnesses H y := ⟨q,by rw [d];exact fun _ _ => rfl⟩
  exact ⟨x,y,k,j,m.2.2.2.2 x y k j⟩

end Data

end
end KSDeck