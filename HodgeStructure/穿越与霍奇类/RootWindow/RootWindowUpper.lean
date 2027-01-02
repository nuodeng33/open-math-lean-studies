import RootWindowCertain

namespace RootWindow

open Finset
open scoped Classical

variable {k U B C T L : Type*} [Field k]
variable [AddCommGroup U] [Module k U] [AddCommGroup B] [Module k B]
variable [AddCommGroup C] [Module k C] [AddCommGroup T] [Module k T]
variable [AddCommGroup L] [Module k L]
variable {l : U →ₗ[k] B} {r : U →ₗ[k] C} {j : B →ₗ[k] T} {w : C →ₗ[k] T}
variable {q : L →ₗ[k] U}

theorem equality_case [FiniteDimensional k U] [FiniteDimensional k B]
    [FiniteDimensional k C] (hl : Function.Surjective l)
    (hu : Module.finrank k U = Module.finrank k B + Module.finrank k C) :
    Module.finrank k (LinearMap.ker l) = Module.finrank k C := by
  have e := surjective_dim hl
  omega

theorem choices {D : Type*} [AddCommGroup D] [Module k D]
    (g : U →ₗ[k] D) (h : ∀ y, ∃ v, l v = y ∧ g v = 0)
    (hg : Function.Surjective g) :
    Function.Surjective (g.domRestrict (LinearMap.ker l)) := by
  intro y
  obtain ⟨x,hx⟩ := hg y
  obtain ⟨z,hz₁,hz₂⟩ := h (l x)
  refine ⟨⟨x-z, LinearMap.mem_ker.mpr (by rw [map_sub,hz₁,sub_self])⟩,?_⟩
  change g (x-z) = y
  rw [map_sub,hz₂,sub_zero,hx]

end RootWindow
