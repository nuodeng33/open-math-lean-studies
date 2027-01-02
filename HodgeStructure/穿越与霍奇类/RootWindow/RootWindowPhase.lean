import RootWindowVariable

namespace RootWindow

open Finset
open scoped Classical

variable {k U B C T L : Type*} [Field k]
variable [AddCommGroup U] [Module k U] [AddCommGroup B] [Module k B]
variable [AddCommGroup C] [Module k C] [AddCommGroup T] [Module k T]
variable [AddCommGroup L] [Module k L]
variable {l : U →ₗ[k] B} {r : U →ₗ[k] C} {j : B →ₗ[k] T} {w : C →ₗ[k] T}
variable {q : L →ₗ[k] U}

structure Jet (l : U →ₗ[k] B) (r : U →ₗ[k] C) (j : B →ₗ[k] T)
    (w : C →ₗ[k] T) (q : L →ₗ[k] U) : Prop where
  roots : Function.Surjective r
  relation : ∀ z, j (l z) = -w (r z)
  invisible : ∀ u, r (q u) = 0
  generate : ∀ y, j y = 0 → ∃ t, l (q t) = y

theorem necessary (h : Jet l r j w q) {z : U} (hz : l z = 0) :
    w (r z) = 0 := by
  have e := h.relation z
  rw [hz,map_zero,eq_comm,neg_eq_zero] at e
  exact e

end RootWindow
