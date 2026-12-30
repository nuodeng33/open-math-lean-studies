import KSFullReceiptAll

namespace KSCob
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
open KSUnary
variable {M : Type} [AddCommGroup M]
variable {E : Pair M}

def null (x : Arrow E) := ∃ (p q : M) (r : Δ → M),
  (E.l p + E.r q = x.a) ∧
  (∀ a, -E.r (r a) - (E.move a p-p) = x.b a) ∧
  (∀ a, E.l (r a) - (E.move a q-q) = x.c a) ∧
  (∀ a b, E.toAction.one r a b = x.d a b)

def subtract (x y : Arrow E) : Arrow E where
  a := x.a-y.a
  b a := x.b a-y.b a
  c a := x.c a-y.c a
  d a b := x.d a b-y.d a b
  one := by
    intro u
    rw [map_sub,map_sub,sub_add_sub_comm,x.one,y.one,map_sub]
    abel
  two := by
    intro u v
    have e : -E.r (x.d u v - y.d u v) = -E.r (x.d u v) - -E.r (y.d u v) := by
      rw [map_sub];abel
    rw [e,x.two,y.two]
    simp only [Action.one,map_sub]
    abel
  three := by
    intro u v
    rw [map_sub,x.three,y.three]
    simp only [Action.one,map_sub]
    abel
  four := by
    intro u v w
    have e : E.toAction.two (fun a b => x.d a b-y.d a b) u v w =
      E.toAction.two x.d u v w - E.toAction.two y.d u v w := by
      simp only [Action.two,map_sub]
      abel
    rw [e,x.four,y.four,sub_zero]

theorem exactness (x : Arrow E) : null x ↔ ∃ p q, E.l p + E.r q = x.a := by
  constructor
  · rintro ⟨p,q,_,h,_⟩
    exact ⟨p,q,h⟩
  rintro ⟨p,q,h⟩
  have condition (a : Δ) : E.l (x.b a + (E.move a p-p)) +
      E.r (x.c a + (E.move a q-q)) = 0 := by
    rw [map_add,map_add,add_add_add_comm,x.one,map_sub,map_sub,←E.left,←E.right,
      sub_add_sub_comm,←map_add,h]
    abel
  choose r m n using fun a => E.regular _ _ (condition a)
  refine ⟨p,q,r,h,fun a => by rw [m,add_sub_cancel_right],
    fun a => by rw [n,add_sub_cancel_right],?_⟩
  intro a b
  apply sub_eq_zero.mp
  apply E.mono
  rw [map_sub,x.three,Action.one,Action.one,map_add,map_sub,←E.left,n,n,n,map_add,map_sub,
    Action.together]
  abel

theorem detected (x : Arrow E) : ¬null x ↔ E.nonzero x.a := not_congr (exactness _)

end
end KSCob