import RootWindowPhase

namespace RootWindow

open Finset
open scoped Classical

variable {k U B C T L : Type*} [Field k]
variable [AddCommGroup U] [Module k U] [AddCommGroup B] [Module k B]
variable [AddCommGroup C] [Module k C] [AddCommGroup T] [Module k T]
variable [AddCommGroup L] [Module k L]
variable {l : U →ₗ[k] B} {r : U →ₗ[k] C} {j : B →ₗ[k] T} {w : C →ₗ[k] T}
variable {q : L →ₗ[k] U}

theorem fix_all (h : Jet l r j w q) (z : U) (hr : w (r z) = 0) :
    ∃ t : L, l (z-q t) = 0 ∧ r (z-q t) = r z := by
  obtain ⟨t,ht⟩ := h.generate (l z) (by rw [h.relation,hr,neg_zero])
  exact ⟨t,by rw [map_sub, ht, sub_self],by rw [map_sub,h.invisible,sub_zero]⟩

theorem roots_iff (h : Jet l r j w q) (c : C) :
    (∃ z : U, l z = 0 ∧ r z = c) ↔ w c = 0 := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact necessary h hz
  · intro hc
    obtain ⟨z,hz⟩ := h.roots c
    obtain ⟨t,h₁,h₂⟩ := fix_all h z (by rwa [hz])
    exact ⟨z-q t,h₁,h₂.trans hz⟩

end RootWindow
