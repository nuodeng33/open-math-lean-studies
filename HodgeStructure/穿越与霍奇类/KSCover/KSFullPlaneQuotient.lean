import KSFullPlaneConnections
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace KSPlane
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSKoszul

def cycles {C : Atlas} (D : Descent C) : AddSubgroup C.Total where
  carrier := {x | D.Cycle x}
  zero_mem' := ⟨C.homZero _,map_zero _⟩
  add_mem' := by
    rintro x y ⟨p,e⟩ ⟨q,h⟩
    exact ⟨C.homAdd p q,by rw [map_add,e,h,add_zero]⟩
  neg_mem' := by
    rintro x ⟨p,e⟩
    exact ⟨by simpa using C.homSub (C.homZero _) p,by rw [map_neg,e,neg_zero]⟩

def cob {C : Atlas} (D : Descent C) : AddSubgroup (cycles D) where
  carrier := {x | D.ZeroClass x.val}
  zero_mem' := ⟨0,C.homZero _,map_zero _⟩
  add_mem' := by
    rintro x y ⟨u,p,e⟩ ⟨v,q,h⟩
    exact ⟨u+v,C.homAdd p q,by rw [map_add,e,h];rfl⟩
  neg_mem' := by
    rintro x ⟨u,p,e⟩
    exact ⟨-u,by simpa using C.homSub (C.homZero _) p,by rw [map_neg,e];rfl⟩

abbrev H {C : Atlas} (D : Descent C) := (cycles D) ⧸ (cob D)

open KSDeck (Γ V I Sec Data plane downstairs)
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable [FiniteDimensional ℂ A]
variable (T : Data A)

def liftCycle : cycles (T.nerve.cech) →+ cycles ((nerve T).cech) where
  toFun x := ⟨up x.val,upCycle T x.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def takeCycle : cycles ((nerve T).cech) →+ cycles T.nerve.cech where
  toFun x := ⟨down x.val,downCycle T x.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def push : H T.nerve.cech →+ H (nerve T).cech :=
  QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp (liftCycle T)) (by
    intro x h
    exact (QuotientAddGroup.eq_zero_iff _).mpr ((upZero T).mpr h))

def pull : H (nerve T).cech →+ H T.nerve.cech :=
  QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp (takeCycle T)) (by
    intro x h
    exact (QuotientAddGroup.eq_zero_iff _).mpr ((downZero T x.property).mpr h))

theorem pullPush (x : H T.nerve.cech) : pull T (push T x) = x := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  rfl

theorem pushPull (x : H (nerve T).cech) : push T (pull T x) = x := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  symm
  change (↑u : H (nerve T).cech) = ↑(liftCycle T (takeCycle T u))
  rw [QuotientAddGroup.eq_iff_sub_mem]
  exact returnZero T u.property

def equivalence : H T.nerve.cech ≃+ H (nerve T).cech where
  toFun := push T
  invFun := pull T
  left_inv := pullPush T
  right_inv := pushPull T
  map_add' := map_add _

end
end KSPlane