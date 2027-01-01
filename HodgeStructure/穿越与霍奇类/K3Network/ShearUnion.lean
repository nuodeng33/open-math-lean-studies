import ShearSlots
import ShearThree
import ShearSquare
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Fintype.Prod

namespace KSShear

variable {B A : Type} [AddCommGroup B] [Fintype B] [DecidableEq B]
variable {n : ℕ}

omit [DecidableEq B] in
theorem cycles (δ : Fin n → B × B) (nx : ∀ t, (δ t).1 ≠ 0) :
    ∃ col : Fin n → B × B → Fin 3,
      ∀ t y, col t y ≠ col t (y-δ t) := by
  classical
  have h (t : Fin n) : ∃ c : B × B → Fin 3, ∀ y, c y ≠ c (y-δ t) := by
    let f : B × B ≃ B × B := {
      toFun := fun y => y - δ t
      invFun := fun y => y + δ t
      left_inv := fun y => sub_add_cancel y _
      right_inv := fun y => add_sub_cancel_right y _ }
    refine three f fun y e => nx t ?_
    have eq : y - δ t = y := e.symm
    have z : δ t = 0 := sub_eq_self.mp eq
    exact congrArg Prod.fst z
  exact ⟨fun t => Classical.choose (h t),fun t => Classical.choose_spec (h t)⟩

/-- One ticket per correction term, indexing disjoint directed blocks.
    Composition is in any semiring, with the selectors made before the arrows. -/
theorem assigned (j f g : ℤ) (δ : Fin n → B × B)
    (nx : ∀ t, (δ t).1 ≠ 0) :
    ∃ (h : ∀ t : Fin n, Ticket j f g t (δ t).1 (δ t).2)
      (col : Fin n → B × B → Fin 3),
      Function.Injective (fun t => (h t).i) ∧
      ∀ t, ¬ out ((h t).i+j-g) f ∧
           (twist (h t).c (δ t)).2 ≠ 0 ∧
           (∀ u, twist (h t).c (bridge (h t).c (δ t) u) =
             ((twist (h t).c u).1, -(twist (h t).c (u+δ t)).2)) ∧
           ∀ k : Fin 3, ∀ A : Type, ∀ [Semiring A], ∀ a d : B × B → A,
             let p y := col t y = k
             let prev y := y-δ t
             let b := bridge (h t).c (δ t)
             (∀ x y, (∑ z : B × B, fromHop p b prev d x z * intoHop p b a z y) =
               if col t y = k ∧ x-δ t = y then d y * a y else 0) ∧
             ∀ z z', (∑ y : B × B, intoHop p b a z' y * fromHop p b prev d y z) = 0 := by
  obtain ⟨h,hin,hg⟩ := batch j f g δ nx
  obtain ⟨col,hc⟩ := cycles δ nx
  refine ⟨h,col,hin,?_⟩
  intro t
  obtain ⟨no,ne,inj,loc⟩ := hg t
  refine ⟨no,ne,loc,?_⟩
  intro k A inst a d
  exact correction (fun y => col t y = k) _ inj (fun y => y-δ t)
    (fun y e e' => hc t y (e.trans e'.symm)) a d

end KSShear