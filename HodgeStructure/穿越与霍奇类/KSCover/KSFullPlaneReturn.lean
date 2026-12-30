import KSFullPlaneTotal

namespace KSPlane
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSKoszul
open KSDeck (Γ V I Sec Data plane downstairs)
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable [FiniteDimensional ℂ A]
variable (T : Data A)

theorem fromZero (m : Γ) : reindex (0,pair (m,0)) 0 = (m,base) :=
  Prod.ext (zero_add m) (cellZero _)

theorem atZero (m : Γ) : reindex (0,pair (m,0)) 1 = (0,base) :=
  Prod.ext (zero_add 0) (cellZero _)

def read (x : (grid A).Row 0) (m : Γ) : Sec A := x (m,base) 3 3

theorem sameSector (x : (grid A).Row 0) (c : (nerve T).cech.compatible x)
    (s : Atlas.single 4 x) (m : Γ) :
    combined KSDeck.f KSDeck.g
      (read x m - read x 0) := by
  have q := ((nerve T).compatibility x s).mp c (0,pair (m,0))
  change combined KSDeck.f KSDeck.g
    (T.move 0 (x (reindex (0,pair (m,0)) 0) 3 3) -
     T.move 0 (x (reindex (0,pair (m,0)) 1) 3 3)) at q
  erw [T.moveZero,T.moveZero,fromZero,atZero] at q
  exact q

theorem sampled {x : (grid A).Total} (h : (nerve T).cech.Cycle x) (m : Γ) (z : V)
    (e : plane z) :
    (x 0 (m,base) 3 3 : Sec A).val z = (x 0 (0,base) 3 3 : Sec A).val z := by
  have q := (nerve T).cech.necessary h.2
  have s : Atlas.single 4 (x 0) := (grid A).rowHom h.1 0 (by decide)
  exact (KSDeck.distinct _ _).mp (sameSector T (x 0) q s m) z e

theorem returnZero {x : (grid A).Total} (h : (nerve T).cech.Cycle x) :
    (nerve T).cech.ZeroClass (x - up (down x)) := by
  apply (nerve T).cech.equalClasses h (upCycle _ (downCycle _ h))
  rintro ⟨m,w⟩
  have t := cellZero w
  subst w
  exact sameSector _ _ ((nerve T).cech.necessary h.2) ((grid A).rowHom h.1 0 (by decide)) m

theorem downZero {x : (grid A).Total} (h : (nerve T).cech.Cycle x) :
    T.nerve.cech.ZeroClass (down x) ↔ (nerve T).cech.ZeroClass x := by
  constructor
  · intro e
    obtain ⟨a,s,f⟩ := (upZero T).mpr e
    obtain ⟨b,t,g⟩ := returnZero T h
    exact ⟨b+a,(grid A).homAdd t s,by rw [map_add,g,f,sub_add_cancel]⟩
  rintro ⟨u,s,t⟩
  exact ⟨down u,downHom s,by rw [←downD,t]⟩

theorem downSame {x y : (grid A).Total} (h : (nerve T).cech.Cycle x)
    (s : (nerve T).cech.Cycle y) :
    T.nerve.cech.ZeroClass (down x - down y) ↔ (nerve T).cech.ZeroClass (x-y) := by
  rw [←map_sub]
  exact downZero _ ⟨(grid A).homSub h.1 s.1,by rw [map_sub,h.2,s.2,sub_zero]⟩

end
end KSPlane