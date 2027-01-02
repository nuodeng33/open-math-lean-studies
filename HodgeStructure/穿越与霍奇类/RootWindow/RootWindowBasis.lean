import RootWindowKernel

namespace RootWindow

open Finset
open scoped Classical

variable {k U B C T L : Type*} [Field k]
variable [AddCommGroup U] [Module k U] [AddCommGroup B] [Module k B]
variable [AddCommGroup C] [Module k C] [AddCommGroup T] [Module k T]
variable [AddCommGroup L] [Module k L]
variable {l : U →ₗ[k] B} {r : U →ₗ[k] C} {j : B →ₗ[k] T} {w : C →ₗ[k] T}
variable {q : L →ₗ[k] U}

theorem root_space [FiniteDimensional k U] (h : Jet l r j w q) :
    Module.finrank k (LinearMap.ker w) +
      Module.finrank k (LinearMap.ker (r.domRestrict (LinearMap.ker l))) =
      Module.finrank k (LinearMap.ker l) := by
  rw [← jets_kernel h]
  exact (r.domRestrict (LinearMap.ker l)).finrank_range_add_finrank_ker

theorem surjective_dim [FiniteDimensional k U] [FiniteDimensional k B]
    (hl : Function.Surjective l) :
    Module.finrank k B + Module.finrank k (LinearMap.ker l) = Module.finrank k U := by
  have e := l.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hl] at e
  simpa using e

end RootWindow
