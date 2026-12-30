import KSFullUnaryField

namespace KSUnary
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSKoszul
open KSDeck (Γ Sec Data V)
open KSPlane (Δ Cell reindex jump grid)
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable [FiniteDimensional ℂ A]
open KSDeck (f g)

namespace Cochain
variable {U : Data A} (q : Cochain U f g)

theorem degree : (grid A).hom 4 q.row := by
  intro p w i j h
  have n : p ≠ length i j := by
    intro e
    exact h (by rw [e,total])
  exact ite_eq_right n

theorem atZero (w : Γ × Cell 0) (i j : Fin 4) :
    (KSPlane.nerve U).cech.D q.row 0 w i j = 0 := by
  change product f g (mask 0 (q.initial (word w.2) w.1)) i j + (0:Sec A) = 0
  rw [vertical,ite_eq_right (by omega),zero_add]

theorem atNext (p : ℕ) (w : Γ × Cell (p+1)) (i j : Fin 4) :
    (KSPlane.nerve U).cech.D q.row (p+1) w i j = 0 := by
  let s := word w.2
  change product f g (mask (p+1) (q.initial s w.1)) i j +
    signed (P:=Sec A) i j ((KSPlane.nerve U).horizontal p (q.row p) w i j : Sec A) = 0
  erw [vertical,q.totalFace]
  by_cases h : p = length i j
  · subst p
    rw [ite_eq_left rfl,ite_eq_left rfl]
    have e := congrFun (q.closed s i j) w.1
    exact (show product f g (q.initial s w.1) i j +
      signed i j (delta (length i j) (q.atSlot i j) s w.1) = 0 by
      change product f g (fun k l => q.atSlot k l s w.1) i j + _ = 0
      rw [project (fun k l => q.atSlot k l s),←selected]
      exact e)
  simp [h,signed]

theorem cycle : (KSPlane.nerve U).cech.Cycle q.row := by
  refine ⟨q.degree,?_⟩
  funext p w i j
  cases p with
  | zero => exact q.atZero w i j
  | succ p => exact q.atNext p w i j

theorem top (m : Γ) (w : Cell 0) :
    q.row 0 (m,w) 3 3 = q.atSlot 3 3 (word w) m :=
  rfl

end Cochain

variable {M : Type} [AddCommGroup M]
variable {N : Type} [AddCommGroup N]
variable {E : Pair M} {F : Pair N} {U : Data A}
variable (C : Coupling E F (transport U) f g) (x : Arrow E) (y : Arrow F)

theorem pure (m : Γ) (w : Cell 0) :
    (C.full x y).row 0 (m,w) 3 3 = C.W x.a y.a m := by
  rw [Cochain.top]
  have h := C.top x y (word w)
  rw [wordZero,Action.identity] at h
  exact congrFun h m

theorem pairCycle :
    (KSPlane.nerve U).cech.Cycle (C.full x y).row ∧
    ∀ m w, (C.full x y).row 0 (m,w) 3 3 = C.W x.a y.a m :=
  ⟨Cochain.cycle _,pure C x y⟩

end
end KSUnary