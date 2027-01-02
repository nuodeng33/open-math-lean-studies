import RootWindowLift

namespace RootWindow

open Finset
open scoped Classical

variable {k U B C T L : Type*} [Field k]
variable [AddCommGroup U] [Module k U] [AddCommGroup B] [Module k B]
variable [AddCommGroup C] [Module k C] [AddCommGroup T] [Module k T]
variable [AddCommGroup L] [Module k L]
variable {l : U →ₗ[k] B} {r : U →ₗ[k] C} {j : B →ₗ[k] T} {w : C →ₗ[k] T}
variable {q : L →ₗ[k] U}

theorem affine [FiniteDimensional k U] [FiniteDimensional k B]
    [FiniteDimensional k C] [FiniteDimensional k T]
    (h : Jet l r j w q) (hw : Function.Surjective w)
    (hu : Module.finrank k U = Module.finrank k B + Module.finrank k C)
    {c : C} (hc : w c = 0) :
    Module.finrank k (LinearMap.ker (r.domRestrict (LinearMap.ker l))) = Module.finrank k T ∧
    Nonempty (LinearMap.ker (r.domRestrict (LinearMap.ker l)) ≃ Solutions l r c) := by
  obtain ⟨z,hz⟩ := (roots_iff h c).mpr hc
  exact ⟨(full_count h hw hu).2, ⟨translate ⟨z,hz⟩⟩⟩

end RootWindow
